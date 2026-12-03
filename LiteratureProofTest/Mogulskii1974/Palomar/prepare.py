#!/usr/bin/env python3
"""Export the pinned Lean sources to an isolated, submodule-free local workspace.

This prepares dependencies only. It does not certify or submit a Palomar result.
"""
import argparse
import io
import json
from pathlib import Path
import subprocess
import tarfile

BASE = 'aba5d25be680b6aa8078cdd02c2a129f9b9ee6a0'
PINS = {
    'mathlib': ('https://github.com/leanprover-community/mathlib4.git',
                '26573066084e6e2aa8526ea358bc43b66d96f970'),
    'BrownianMotion': ('https://github.com/maix00/brownian-motion.git',
                       'baaa2468da869e15e1654cbe416e55a5dc9d08b5'),
}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    destination = args.destination.resolve()
    if destination.exists():
        parser.error('destination must not exist; existing work is never overwritten')
    # Archive committed content only: concurrent/untracked work is not consumed.
    archive = subprocess.check_output(['git', 'archive', BASE], cwd=root)
    destination.mkdir(parents=True)
    with tarfile.open(fileobj=io.BytesIO(archive)) as source:
        source.extractall(destination, filter='data')
    (destination / '.gitmodules').unlink(missing_ok=True)
    lakefile = destination / 'lakefile.toml'
    text = lakefile.read_text()
    for name, (url, revision) in PINS.items():
        old = f'path = "Vendor/{"Mathlib" if name == "mathlib" else name}"'
        if text.count(old) != 1:
            raise RuntimeError(f'expected one path requirement for {name}')
        text = text.replace(old, f'git = "{url}"\nrev = "{revision}"')
    text = '\n'.join(line for line in text.splitlines()
                     if 'pinned by the Git submodule' not in line) + '\n'
    lakefile.write_text(text)
    # Preserve all transitive pins; replace only the two direct path packages.
    manifest_file = destination / 'lake-manifest.json'
    manifest = json.loads(manifest_file.read_text())
    for package in manifest['packages']:
        if package['name'] not in PINS:
            continue
        name = package['name']
        url, revision = PINS[name]
        package.clear()
        package.update(type='git', scope='', name=name, url=url, rev=revision,
                       inputRev=revision, subDir=None, inherited=False,
                       manifestFile='lake-manifest.json', configFile='lakefile.toml'
                       if name == 'BrownianMotion' else 'lakefile.lean')
    manifest_file.write_text(json.dumps(manifest, indent=2) + '\n')
    (destination / 'PALOMAR_PREPARATION.json').write_text(json.dumps({
        'source_revision': BASE, 'status': 'dependency preparation; not submission-ready',
        'canonical_mathlib_equivalence': 'requires fork diff audit and build',
        'challenge_solution_comparator': 'not yet validated',
    }, indent=2) + '\n')
    print(destination)

if __name__ == '__main__':
    main()
