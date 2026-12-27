"""Build all proof sources in a new directory. Invoke from lean/ with lake env."""
import argparse
import concurrent.futures as futures
import graphlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def compile_all(out, workers):
    start = time.monotonic()
    lean = Path.cwd()
    src = lean / "proof"
    subprocess.run([sys.executable, "verify.py", "--structural"], check=True)
    graph = json.loads(Path("modules.json").read_text())
    out.mkdir(parents=True, exist_ok=False)
    objects = out / "objects"
    logs = out / "logs"
    objects.mkdir()
    logs.mkdir()
    libs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(objects), *libs]), LEAN_NUM_THREADS="1")

    def build(name):
        before = time.monotonic()
        target = Path(*name.split("."))
        obj = objects / target.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        vendor = name.startswith("SphericalCrystallization.External.") or name == "SphericalCrystallization.FastIntervals"
        flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if vendor else ["-DwarningAsError=true"]
        cmd = ["lean", *flags, "-o", obj, target.with_suffix(".lean")]
        log = logs / (name + ".txt")
        with log.open("w") as f:
            result = subprocess.run(cmd, cwd=src, env=env, stdout=f, stderr=subprocess.STDOUT)
        if result.returncode or not obj.is_file():
            raise RuntimeError(f"{name}: exit {result.returncode}\n{log.read_text()}")
        return time.monotonic() - before

    # Give precedence to long chains, without changing any dependency.
    depth = dict.fromkeys(graph, 0)
    for name in reversed(list(graphlib.TopologicalSorter(graph).static_order())):
        for dep in graph[name]:
            depth[dep] = max(depth[dep], depth[name] + 1)
    graph_order = graphlib.TopologicalSorter(graph)
    graph_order.prepare()
    ready, running = [], {}
    count = 0
    with futures.ThreadPoolExecutor(workers) as pool:
        while graph_order.is_active():
            ready.extend(graph_order.get_ready())
            ready.sort(key=depth.get)
            while ready and len(running) < workers:
                name = ready.pop()
                running[pool.submit(build, name)] = name
            for task in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                name = running.pop(task)
                duration = task.result()
                graph_order.done(name)
                count += 1
                print(f"{count}/{len(graph)} {name} {duration:.2f}s elapsed={time.monotonic()-start:.2f}s", flush=True)
    (out / "built").write_text(str(count) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    compile_all(args.output.resolve(), args.jobs)
