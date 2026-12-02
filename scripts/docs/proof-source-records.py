"""Offline MerLean lexical census over the pinned documentation snapshot.

No elaboration, model call, shell command or access to project proof state.
The pinned upstream private API is deliberately isolated here.
"""
import hashlib
import json
import pathlib
import re
from merlean_vendor.lean_parser import DependencyAnalyzer

root = pathlib.Path(__file__).resolve().parents[2]
vendor = pathlib.Path(__file__).resolve().parent / 'merlean_vendor'
upstream = json.loads((vendor / 'UPSTREAM.json').read_text())
for filename, expected in upstream['files'].items():
    if hashlib.sha256((vendor / filename).read_bytes()).hexdigest() != expected:
        raise ValueError(f'Pinned MerLean file changed: {filename}')
bundle = json.loads((root / 'docs/proofs/sources.json').read_text())
analyzer = DependencyAnalyzer(root)
records = {}
for key, source in bundle['sources'].items():
    # Lean 4 module-system modifiers are newer than this upstream census.
    # Replace only leading public modifiers; preserve character/line offsets.
    content = re.sub(r'(?m)^(\s*)public(?=\s+(?:theorem|lemma|def|abbrev)\b)',
                     lambda m: m[1] + ' ' * 6, source['text'])
    records[key] = analyzer._extract_declaration_records(content)
print(json.dumps(records, ensure_ascii=False))
