#!/usr/bin/env python3
"""Compatibility entry point for the independently installable simulator."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'simulation' / 'src'))
from branchingprocess_sim.cli import *  # noqa: F403 - preserve the existing script API

if __name__ == '__main__':
    raise SystemExit(main())
