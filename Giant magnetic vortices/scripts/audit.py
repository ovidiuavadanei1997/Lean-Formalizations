"""Validate the release contents and run Lean's full statement and axiom probe."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))


def check_sources():
    hashes = read('verification/source-lock.json')
    for name, digest in hashes.items():
        path = ROOT / name
        require(path.is_file() and not path.is_symlink(), f'Missing or linked file: {name}')
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f'Changed: {name}')
    files = set()
    for entry in ROOT.iterdir():
        if entry.name in {'.git', '.lake', '.verification'}:
            continue
        require(not entry.is_symlink(), f'Symlink: {entry}')
        for f in entry.rglob('*') if entry.is_dir() else [entry]:
            require(not f.is_symlink(), f'Symlink: {f}')
            if f.suffix == '.lean':
                files.add(f.relative_to(ROOT).as_posix())
    require(files == {s for s in hashes if s.endswith('.lean')}, 'Lean source inventory changed')
    config = read('comparator.json')
    require(config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
            and config['definition_names'] == [] and set(config['permitted_axioms']) == ALLOWED,
            'Unexpected comparison policy')
    targets = config['theorem_names']
    for name in sorted(files):
        s = (ROOT / name).read_text(encoding='utf-8')
        code = re.sub(r'/-.*?-/|--[^\n]*', ' ', s, flags=re.S)
        require(re.match(r'\s*module\b', code) and len(s.splitlines()) <= 10000, name)
        require(not re.search(r'\b(axiom|admit|sorryAx|ofReduceBool|native_decide|unsafe|implemented_by)\b', code), name)
        imports = re.findall(r'^(?:public )?import (\S+)', code, re.M)
        if name == 'Challenge.lean':
            require(all(m.startswith('Mathlib.') for m in imports), 'Unexpected Challenge import')
            require(len(s.splitlines()) <= 1000 and len(s.encode()) <= 102400, 'Challenge size')
            require(len(targets) == len(set(targets)) == code.count('by sorry') == 6, 'Hole count')
            require(set(re.findall(r'^theorem (\S+)', code, re.M)) ==
                    {t.split('.')[-1] for t in targets}, 'Theorem list')
        else:
            require(not re.search(r'\bsorry\b', code), name)
            require(all(m.split('.')[0] in {'GiantVortex', 'Mathlib', 'Lean', 'Std', 'Init'}
                        for m in imports), f'Unexpected import in {name}')
    records = read('verification/results.json')['results']
    require(len(records) == len({r['declaration'] for r in records}) == 53, 'Result count')
    probe = (ROOT / 'verification/Statements.lean').read_text(encoding='utf-8')
    expected = set(re.findall(r'^#print axioms (\S+)', probe, re.M))
    require(len(expected) == 185 and len(re.findall(r'^example\b', probe, re.M)) == 66, 'Probe size')
    for r in records:
        require({r['declaration'], r['implementation']} <= expected, r['statement'])
    require(set(targets) <= expected, 'Missing comparison target')
    print(f'Checked {len(files)} Lean files, {len(records)} numbered results, {len(targets)} comparison targets.')
    return expected


def check_lean(filename, expected):
    run = subprocess.run(['lake', 'env', 'lean', filename],
                         cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8')
    print(run.stdout, end='')
    require(run.returncode == 0, 'Lean statement probe failed')
    found = {}
    pattern = r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$"
    for name, group in re.findall(pattern, run.stdout, re.M):
        axioms = {s.strip() for s in group.split(',') if s.strip()}
        require(name not in found and axioms <= ALLOWED, f'{name}: {axioms}')
        found[name] = axioms
    require(set(found) == expected, f'Unexpected or missing reports: {set(found) ^ expected}')
    print(f'{filename} passed with {len(found)} axiom checks.')


if __name__ == '__main__':
    require(len(sys.argv) == 1, 'Usage: python3 scripts/audit.py')
    check_lean('verification/Statements.lean', check_sources())
    check_lean('verification/Threshold.lean', {
        'GiantVortex.Threshold.threshold_obstruction',
        'GiantVortex.Threshold.no_common_threshold',
        'GiantVortex.Threshold.uniform_below_fixed_exponent',
    })
    print('Passed 66 full-type tests and 188 axiom checks.')
