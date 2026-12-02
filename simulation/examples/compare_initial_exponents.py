"""Compatibility example; the installed package owns the experiment implementation."""
from branchingprocess_sim.experiments import main
if __name__ == '__main__':
    raise SystemExit(main())
