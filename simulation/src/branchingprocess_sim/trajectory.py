"""Seeded early-time endpoint trajectories, exported before HTML presentation."""
from __future__ import annotations
import argparse
import json
import math
from pathlib import Path
from . import __version__
from .cli import run_experiment

TIMES = [0.01, 0.025, 0.05, 0.1, 0.2, 0.4, 0.6, 0.8, 1.0]


def export_trajectories(output: Path, source_ref: str, capacity: int = 256,
                        replicates: int = 12, seed: int = 20261202,
                        exponents: list[float] | None = None, svg: bool = False) -> dict:
    exponents = [0.0, 0.5] if exponents is None else exponents
    output.mkdir(parents=True, exist_ok=True)
    cases = []
    for index, exponent in enumerate(exponents):
        run = run_experiment(capacity, exponent, TIMES, replicates, seed + index,
                             candidate_budget=2_000_000)
        observations = [{'scaled_time': 0.0, 'actual_scaled_time': 0.0, 'generation': 0,
                         'scaled_frontier_positions': [0.0] * replicates,
                         'mean_scaled_frontier': 0.0, 'normal_approx_95_half_width': 0.0},
                        *[{**item,'actual_scaled_time':item['generation']/math.log(capacity)**3} for item in run['observations']]]
        identifier = f'case-{index}'
        cases.append({'id': identifier, 'a': exponent, 'run': run,
                      'observations': observations, 'frames': []})
    data = {
        'schema': 'frontier-trajectory-v1', 'id': 'early-time-endpoint',
        'title': 'The initial layer and the positive-time endpoint reference',
        'question': 'How do early finite-capacity trajectories compare with the positive-time reference, starting from deterministic zero positions?',
        'interpretation': 'Every particle starts at zero. For a positive initial exponent, the positive-time asymptotic reference has right limit minus a at time zero. It is not an initial condition. The endpoint theorem excludes zero time and makes no uniform path-limit claim. The observed transient is numerical evidence about this finite model, not a proof of the theorem or a finite-N error rate.',
        'software': {'name': 'branchingprocess-sim', 'version': __version__, 'source_ref': source_ref},
        'parameters': {'N': capacity, 'a': exponents, 'replicates_per_case': replicates,
                       'master_seed': seed, 'positive_times': TIMES},
        'units': {'time': 'actual generation / (log N)^3; requested observation times are rounded down to generations', 'frontier': 'potential / log N'},
        'uncertainty': 'The band is sample mean +/- 1.96 standard errors across independent replicate trajectories. It is a descriptive normal approximation, not simultaneous coverage or a bound on finite-N bias. Times within each replicate share a trajectory; exponent groups use different seeds.',
        'model_conditions': [
            'Each parent has 1+Bernoulli(exp(1/pi^2)-1) children; displacements are independent Normal(2/pi^2,2/pi^2). Retain the N leftmost children.',
            'E[number]*E[exp(-X)]=1. The tilted mean is zero and its variance is 2/pi^2, giving the reference coefficient one.',
            'Bounded offspring and Gaussian moments satisfy the analytic moment and tail checks; this simulator has no Lean-verified implementation bridge.'
        ],
        'reproduce': f'branchingprocess-trajectories --N {capacity} --a {" ".join(map(str,exponents))} --replicates {replicates} --seed {seed} --source-ref {source_ref} --output-dir trajectory' + (' --svg' if svg else ''),
        'cases': cases,
    }
    if svg:
        import matplotlib
        matplotlib.use('Agg')
        import matplotlib.pyplot as plt
        matplotlib.rcParams['svg.hashsalt'] = 'frontier-trajectory-v1'
        low = min([-case['a'] for case in cases] + [x for case in cases for item in case['observations'] for x in item['scaled_frontier_positions']]) - 0.15
        high = max([1-case['a'] for case in cases] + [x for case in cases for item in case['observations'] for x in item['scaled_frontier_positions']]) + 0.15
        for case in cases:
            for frame_index, current in enumerate(case['observations']):
                history = case['observations'][:frame_index+1]
                times = [item['actual_scaled_time'] for item in history]
                means = [item['mean_scaled_frontier'] for item in history]
                widths = [item['normal_approx_95_half_width'] for item in history]
                fig, ax = plt.subplots(figsize=(8.0, 4.5), constrained_layout=True)
                for replicate in range(replicates):
                    ax.plot(times, [item['scaled_frontier_positions'][replicate] for item in history],
                            color='0.65', alpha=0.65, linewidth=0.8,
                            label='replicate paths' if replicate == 0 else None)
                ax.fill_between(times, [m-w for m,w in zip(means,widths)],
                                [m+w for m,w in zip(means,widths)], color='#237b87', alpha=0.2,
                                label='mean +/- 1.96 SE')
                ax.plot(times, means, 'o-', color='#183138', markersize=3, label='sample mean')
                ax.plot([0.0001, 1.0], [0.0001-case['a'], 1.0-case['a']], '--',
                        color='#b54c1a', label='positive-time reference')
                ax.plot([0], [-case['a']], 'o', color='#b54c1a', markerfacecolor='white',
                        markersize=7, clip_on=False)
                ax.plot([0], [0], 'o', color='#183138', markersize=3, clip_on=False)
                ax.set(xlim=(0,1), ylim=(low,high), xlabel=r'$t = k/(\log N)^3$',
                       ylabel=r'$\min V/\log N$',
                       title=f'N = {capacity}; a = {case["a"]:g}; revealed through t = {current["actual_scaled_time"]:.4f}')
                ax.grid(alpha=0.15);ax.legend(loc='upper left',fontsize=8)
                asset=f'{case["id"]}-{frame_index:02}.svg'
                caption=(f'Requested time {current["scaled_time"]:g}; realized scaled time {current["actual_scaled_time"]:.4f}, generation {current["generation"]}. '
                         f'Sample mean {current["mean_scaled_frontier"]:.4f}; descriptive 1.96-SE half-width {current["normal_approx_95_half_width"]:.4f}. '
                         'The open reference marker at time zero denotes its right limit, while actual particles start at zero.')
                fig.savefig(output/asset, metadata={'Date':None,'Description':caption});plt.close(fig)
                case['frames'].append({'asset':asset,'alt':f'Observed frontier histories for initial exponent {case["a"]:g}, revealed through scaled time {current["actual_scaled_time"]:.4f}',
                                       'caption':caption,'width':800,'height':450})
        data['software']['plotting'] = 'Matplotlib '+matplotlib.__version__
    (output/'trajectory.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n',encoding='utf-8')
    (output/'schema.json').write_text(Path(__file__).with_name('trajectory.schema.json').read_text(),encoding='utf-8')
    return data


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--N',type=int,default=256)
    parser.add_argument('--a',type=float,nargs='+',default=[0.0,0.5])
    parser.add_argument('--replicates',type=int,default=12)
    parser.add_argument('--seed',type=int,default=20261202)
    parser.add_argument('--source-ref',default=__version__)
    parser.add_argument('--output-dir',type=Path,required=True)
    parser.add_argument('--svg',action='store_true')
    args=parser.parse_args()
    data=export_trajectories(args.output_dir,args.source_ref,args.N,args.replicates,args.seed,args.a,args.svg)
    print(f'{len(data["cases"])} trajectory cases; '+str(sum(case['run']['cost']['candidate_positions_generated'] for case in data['cases']))+' generated child positions.')
    return 0
