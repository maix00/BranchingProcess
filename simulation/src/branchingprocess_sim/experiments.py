"""A bounded example driven by a finite-capacity endpoint question."""
import argparse
from pathlib import Path
from .cli import run_experiment
from .artifacts import write_comparison


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',type=Path,required=True)
    parser.add_argument('--source-ref',default='0.1.0')
    args = parser.parse_args()
    runs = [run_experiment(64,a,[0.5,1.0],8,20261202+i,candidate_budget=100000)
            for i,a in enumerate([0.0,0.5,1.0])]
    data = write_comparison(runs,args.output_dir,args.source_ref)
    print(f"Wrote {len(data['table']['rows'])} diagnostic rows and SVG; "
          f"{sum(r['cost']['candidate_positions_generated'] for r in runs)} child positions generated.")
    return 0
