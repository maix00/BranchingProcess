"""Offline MerLean lexical census over the pinned documentation snapshot.

No elaboration, model call, shell command or access to project proof state.
The pinned upstream private API is deliberately isolated here.
"""
import json
import pathlib
import re
from merlean_vendor.lean_parser import DependencyAnalyzer

root = pathlib.Path(__file__).resolve().parents[2]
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
