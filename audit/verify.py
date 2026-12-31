"""Build the formal project and check the examples without a solver or market data."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def check_axioms():
    main = ROOT / 'FourFixedStrikes.lean'
    expected = re.findall(r'^#print axioms (\S+)$', main.read_text(encoding='utf8'), re.M)
    output = run('lake', 'env', 'lean', main.name, stdout=subprocess.PIPE,
                 encoding='utf8').stdout
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    if not expected or [name for name, _ in rows] != expected:
        raise ValueError('Missing or unexpected axiom report\n' + output)
    for name, names in rows:
        extra = set(names.replace(',', ' ').split()) - {'propext', 'Classical.choice', 'Quot.sound'}
        if extra:
            raise ValueError(f'{name} uses additional axioms {extra}')
    print(f'Checked dependencies of {len(rows)} declarations.', flush=True)


def check_sources():
    # Regenerate on a private copy so a failed comparison never changes the evidence.
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for file in ('atoms.py', 'generate.py'):
            (tmp / file).write_bytes((ROOT / 'four' / file).read_bytes())
        run(sys.executable, '-B', '-S', tmp / 'generate.py')
        for letter in 'OFGHIJ':
            name = f'Row{letter}.lean'
            if (tmp / name).read_bytes() != (ROOT / 'four' / name).read_bytes():
                raise ValueError(f'Generated file differs from four/{name}')
    print('Regenerated six identical Lean tables.', flush=True)


if __name__ == '__main__':
    run('lake', 'build')
    check_axioms()
    check_sources()
    for path in ['literature/three_strikes.py', 'literature/four_strikes.py', 'audit/quote_table.py']:
        run(sys.executable, '-B', '-S', path)
    print('PASS. Lean declarations, tables, rational witnesses and CSV exports agree.')
