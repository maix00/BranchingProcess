#!/usr/bin/env python3
"""Read a fixed Git revision before a dependency checkout/cache exists."""
import json
from pathlib import Path
import re
import sys


def revision(name, manifest):
    packages = [p for p in manifest['packages'] if p['name'] == name]
    if len(packages) != 1:
        raise ValueError(f'expected one dependency named {name}')
    package = packages[0]
    pin = package.get('rev', '')
    if package.get('type') != 'git' or not re.fullmatch('[0-9a-f]{40}', pin):
        raise ValueError(f'{name} must have a full fixed Git revision')
    return pin


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[1]
    print(revision(sys.argv[1], json.loads((root / 'lake-manifest.json').read_text())))
