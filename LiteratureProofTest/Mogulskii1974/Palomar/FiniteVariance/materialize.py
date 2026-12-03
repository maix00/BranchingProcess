#!/usr/bin/env python3
"""Materialize the independent local project outside ordinary literature globs."""
from pathlib import Path
import json
import shutil

source = Path(__file__).resolve().parent
root = source.parents[3]
target = root / '.lake' / 'palomar-candidate'
target.mkdir(parents=True, exist_ok=True)
for name in ['Challenge', 'Solution']:
    (target / (name + '.lean')).write_text((source / (name + '.lean.in')).read_text())
for name in ['comparator.json', 'formalization.yaml']:
    shutil.copyfile(source / name, target / name)
shutil.copyfile(root / 'lean-toolchain', target / 'lean-toolchain')
(target / 'lakefile.toml').write_text('''name = "MogulskiiFiniteVariance"
packagesDir = "../packages"
defaultTargets = ["Solution"]
[[require]]
name = "BranchingProcess"
path = "../.."
[[lean_lib]]
name = "Challenge"
[[lean_lib]]
name = "Solution"
''')
manifest = json.loads((root / 'lake-manifest.json').read_text())
manifest['name'] = 'MogulskiiFiniteVariance'
manifest['packagesDir'] = '../packages'
for package in manifest['packages']:
    package['inherited'] = True
manifest['packages'].append(dict(type='path', scope='', name='BranchingProcess',
    dir='../..', copy=False, inherited=False, manifestFile='lake-manifest.json',
    configFile='lakefile.toml'))
(target / 'lake-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(target)
