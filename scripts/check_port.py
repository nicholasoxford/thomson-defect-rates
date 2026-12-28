"""Compare the Palomar tree to the exact ZIP from the main release."""
from pathlib import Path
import argparse
import hashlib
import json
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
        extra = (b'public import Mathlib.Analysis.Calculus.Deriv.Comp\n'
                 b'public import Mathlib.Analysis.Calculus.Deriv.Pow\n'
                 b'public import Mathlib.Analysis.Calculus.MeanValue\n')
    elif filename == 'CellTileBase.lean':
        extra = b'public import Mathlib.Analysis.SpecialFunctions.PolarCoord\n'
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


def check_statements(path):
    """All six proved declarations must be verbatim in the archived client."""
    original = path.read_bytes()
    if hashlib.sha256(original).hexdigest() != '00b5989199633b7544f2bdf527386f955aa9a2e6d805d7ef17a773aba1976e8c':
        raise ValueError("Unexpected statement client checksum")
    verified = (ROOT / 'Verified.lean').read_text()
    solution = (ROOT / 'Solution.lean').read_text()
    challenge = (ROOT / 'Challenge.lean').read_text()
    registry = (ROOT / 'RegistryDefinitions.lean').read_text()
    claims = json.loads((ROOT / 'comparator.json').read_text())['theorem_names']

    def declarations(text):
        return re.findall(r'^theorem .*?(?=\n\n)', text, re.M | re.S)

    bodies = declarations(verified)
    names = [body.split()[1] for body in bodies]
    if len(set(names)) != 6 or ['DefectRates.Thomson.Audit.' + n for n in names] != claims:
        raise ValueError("Expected the six advertised theorems")
    if any(body.encode() not in original for body in bodies):
        raise ValueError("Verified differs from the released declarations")
    sigs = [body.split(' :=', 1)[0] for body in bodies]
    if declarations(challenge) != [s + ' := by\n  sorry' for s in sigs]:
        raise ValueError("Challenge statements differ from the release")
    arguments = {'shrinking': ' η pos lim M', 'shared_budget': ' x b'}
    expected = [s + ' :=\n  _root_.Thomson.Audit.' + n + arguments.get(n, '')
                for n, s in zip(names, sigs)]
    if declarations(solution) != expected:
        raise ValueError("Solution must apply each released theorem directly")

    def definitions(text):
        start = text.index('@[expose] public section')
        end = text.index('\nend Thomson\n', start) + len('\nend Thomson\n')
        return text[start:end]

    if definitions(challenge) != definitions(registry):
        raise ValueError("Different definitions in Challenge and RegistryDefinitions")
    for source in [verified, registry, solution]:
        if re.search(r'\b(axiom|admit|sorry|sorryAx|native_decide|Challenge)\b',
                     re.sub(r'/-!.*?-/', '', source, flags=re.S)):
            raise ValueError("Unexpected dependency or escape in the solution")
    print("Six released proofs, direct applications, specifications and names match.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('statements', type=Path)
    args = parser.parse_args()
    check(args.archive)
    check_statements(args.statements)
