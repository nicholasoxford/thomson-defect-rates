"""Compare the Palomar tree to the exact ZIP from the main release."""
from pathlib import Path
import argparse
import hashlib
import re
import zipfile

DIGEST = '1ef15196cd711b194600fa4fd82217ff4eb88c2f04336eb50661287e2ebd202e'
ROOT = Path(__file__).resolve().parents[1]


def convert(data, filename):
    if re.search(rb'^module[ \t]*$', data, re.M):
        return data
    imports = list(re.finditer(rb'^import .+$', data, re.M))
    if not imports:
        raise ValueError("missing imports")
    start = data[:imports[-1].end()]
    extra = b''
    if filename == 'GeoGreenDisk.lean':
        # Previously available only through transitive private imports.
        extra = (b'public import Mathlib.Analysis.Calculus.Deriv.Pow\n'
                 b'public import Mathlib.Analysis.Calculus.MeanValue\n')
    return (b'module\n\n' + extra + re.sub(rb'^import ', b'public import ', start, flags=re.M)
            + b'\n\n@[expose] public section' + data[len(start):])


def check(archive):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Unexpected ZIP checksum")
    files = set()
    changed = 0
    with zipfile.ZipFile(archive) as z:
        for name in z.namelist():
            if not name.endswith('.lean') or 'proof/' not in name:
                continue
            original = z.read(name)
            p = ROOT / 'Proof' / name.split('proof/', 1)[1]
            files.add(p)
            current = p.read_bytes()
            if convert(original, p.name) != current:
                raise ValueError(f'Unexpected change to {p.name}')
            changed += current != original
    if len(files) != 732 or files != set((ROOT / 'Proof').rglob('*.lean')):
        raise ValueError('Unexpected source inventory')
    print(f'{len(files)} modules matched. {changed} header conversions, '
          f'{len(files)-changed} byte-identical, no other changes.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    check(parser.parse_args().archive)
