#!/usr/bin/env python3
"""One-off exact exported-type audit of the BranchProc ownership migration.

Feed native branchproc_inventory.lean output from the frozen baseline and the
new tree. This is not a source parser or a new routine library verification gate.
Generated hidden names are mapped from the baseline native private inventory;
reviewed native-parent and anonymous-instance exceptions are explicit JSON data.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path


def records(path):
    return {row['name']: row for line in path.open() if (row := json.loads(line))}


def shape(expr, levels, names):
    if not isinstance(expr, list):
        return expr
    if expr and expr[0] == 'param':
        return ['param', levels.index(expr[1]) if expr[1] in levels else expr[1]]
    result = [shape(value, levels, names) for value in expr]
    if expr and expr[0] in ('const', 'proj'):
        result[1] = names.get(expr[1], expr[1])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--before', type=Path, required=True)
    parser.add_argument('--after', type=Path, required=True)
    parser.add_argument('--private-before', type=Path, required=True)
    parser.add_argument('--exceptions', type=Path, default=Path(
        'docs/development/branchproc-generated-name-exceptions.json'))
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--map-output', type=Path, required=True)
    args = parser.parse_args()
    before, after = records(args.before), records(args.after)
    names = {n: row['proposed_name'] for n, row in records(args.private_before).items()}
    names.update({n: 'BranchProc.' + n for n in before})
    exceptions = json.loads(args.exceptions.read_text())
    assert set(exceptions) <= set(before), 'exception without an original exported declaration'
    names.update({n: row['name'] for n, row in exceptions.items()})
    assert len({names[n] for n in before}) == len(before), 'noninjective declaration map'
    errors = []
    for name, row in before.items():
        target = after.get(names[name])
        if target is None:
            errors.append([name, 'missing'])
            continue
        if target['module'] != 'BranchProc.' + row['module']:
            errors.append([name, 'defining module changed'])
        if target['representation'] != row['representation']:
            errors.append([name, 'declaration kind changed'])
        if shape(row['type_shape'], row['level_parameters'], names) != shape(
                target['type_shape'], target['level_parameters'], {}):
            errors.append([name, 'exported type changed'])
    for name in sorted(set(after) - {names[n] for n in before}):
        errors.append([name, 'unexpected exported declaration'])
    mapping = 'before\tafter\tbefore_module\tafter_module\n' + ''.join(
        f"{n}\t{names[n]}\t{before[n]['module']}\t{after[names[n]]['module']}\n"
        for n in sorted(before) if names[n] in after)
    args.map_output.write_bytes(gzip.compress(mapping.encode(), mtime=0))
    result = {
        'before_exported_declarations': len(before), 'after_exported_declarations': len(after),
        'reviewed_generated_name_exceptions': len(exceptions), 'errors': errors,
        'comparison': 'Exact native expression trees, modulo audited constant/module renaming, binder names, metadata, and universe parameter names; binder kinds and order preserved.',
        'map_sha256': hashlib.sha256(args.map_output.read_bytes()).hexdigest(),
        'inputs': {str(path): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in [args.before, args.after, args.private_before, args.exceptions]},
    }
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'inputs'}, indent=2))
    raise SystemExit(bool(errors))


if __name__ == '__main__':
    main()
