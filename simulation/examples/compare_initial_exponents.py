"""Small diagnostic: finite-N endpoint discrepancy at three initial exponents.

Requires the installed branchingprocess-sim package. No browser, Lean, or NumPy.
"""
import argparse
import json
from pathlib import Path
from branchingprocess_sim import __version__, run_experiment


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    runs = [run_experiment(capacity=64, exponent=a, times=[0.5, 1.0],
                          replicates=8, master_seed=20261202 + i,
                          candidate_budget=100000)
            for i, a in enumerate([0.0, 0.5, 1.0])]
    data = {'schema_version': 1, 'package_version': __version__,
            'question': 'At N=64, how does endpoint discrepancy from t-a vary with the initial exponent?',
            'interpretation': 'Installation/diagnostic example; eight replicates do not establish asymptotic accuracy or exact confidence coverage.',
            'runs': runs}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n')
    print('a    t    generation    mean minus (t-a)    descriptive 1.96 SE')
    for run in runs:
        for point in run['observations']:
            print(f"{run['parameters']['a']:<4g} {point['scaled_time']:<4g} "
                  f"{point['generation']:<13d} "
                  f"{point['mean_scaled_frontier']-point['theoretical_limit']:<21.4f} "
                  f"{point['normal_approx_95_half_width']:.4f}")


if __name__ == '__main__':
    main()
