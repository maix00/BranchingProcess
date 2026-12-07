#!/usr/bin/env python3
"""Run Mathlib's style linter over every Lean source module in this project."""

from pathlib import Path
import subprocess
import sys


LEAN_ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOTS = ("BranchProc",)
# Windows caps a process command line at 32767 UTF-16 code units, so there the
# module list is passed in batches that stay well below that cap. Every module is
# still linted exactly once, in sorted order, and the first failing batch ends the
# run. POSIX systems have no comparable cap, so they keep one invocation.
ARGV_BUDGET = 24000 if sys.platform == 'win32' else None


def project_modules() -> list[str]:
    return sorted(
        ".".join(path.relative_to(LEAN_ROOT).with_suffix("").parts)
        for root in SOURCE_ROOTS
        for path in [LEAN_ROOT / f"{root}.lean", *(LEAN_ROOT / root).rglob("*.lean")]
        if path.is_file()
    )


def batches(modules: list[str], budget: int | None = ARGV_BUDGET) -> list[list[str]]:
    """Split `modules` into consecutive groups whose joined size stays under `budget`.

    A budget of None means the platform has no command-line cap and the whole list
    goes to the linter in one invocation.
    """
    if budget is None:
        return [list(modules)] if modules else []
    groups: list[list[str]] = []
    current: list[str] = []
    size = 0
    for module in modules:
        extra = len(module) + 1
        if current and size + extra > budget:
            groups.append(current)
            current, size = [], 0
        current.append(module)
        size += extra
    if current:
        groups.append(current)
    return groups


def main() -> int:
    modules = project_modules()
    if not modules:
        print("no project Lean modules found", file=sys.stderr)
        return 1
    groups = batches(modules)
    print(f"Running Mathlib lint-style on {len(modules)} project modules "
          f"in {len(groups)} batch(es).")
    for index, group in enumerate(groups, start=1):
        if len(groups) > 1:
            print(f"[{index}/{len(groups)}] {len(group)} modules", flush=True)
        code = subprocess.run(
            ["lake", "exe", "lint-style", *group], cwd=LEAN_ROOT, check=False
        ).returncode
        if code:
            return code
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
