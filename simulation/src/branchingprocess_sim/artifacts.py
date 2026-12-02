"""Portable experiment artifacts: data and a static accessible SVG; no website imports."""
from __future__ import annotations
import json
from pathlib import Path
from . import __version__


def write_comparison(runs: list[dict], output: Path, source_ref: str, with_svg: bool = False) -> dict:
    output.mkdir(parents=True, exist_ok=True)
    rows = []
    for run in runs:
        for item in run['observations']:
            rows.append({'a': run['parameters']['a'], 't': item['scaled_time'],
                         'generation': item['generation'],
                         'discrepancy': item['mean_scaled_frontier'] - item['theoretical_limit'],
                         'half_width': item['normal_approx_95_half_width']})
    data = {
        'artifact_schema': 'research-experiment-v1', 'id': 'initial-exponent-discrepancy',
        'title': 'Finite-capacity endpoint discrepancy by initial exponent',
        'question': 'At N=64, how does endpoint discrepancy from t-a vary with the initial exponent?',
        'software': {'name': 'branchingprocess-sim', 'version': __version__, 'source_ref': source_ref},
        'parameters': {'N': 64, 'a': [0, 0.5, 1], 't': [0.5, 1], 'replicates_per_a': 8,
                       'master_seeds': [20261202, 20261203, 20261204]},
        'units': {'t': 'generation / (log N)^3', 'discrepancy': 'potential / log N',
                  'half_width': 'potential / log N'},
        'model_conditions': [
            'Each parent has 1+Bernoulli(exp(1/pi^2)-1) children; each child displacement is independent Normal(2/pi^2,2/pi^2).',
            'Children are nonempty and the mean child count exceeds one. E[number]*E[exp(-X)]=exp(1/pi^2)*exp(-1/pi^2)=1.',
            'Exponential tilting gives mean zero and variance 2/pi^2, hence pi^2*sigma^2/2=1.',
            'These model checks are analytic calculations, not a Lean-verified instantiation of the simulator.',
            'Bounded child count and Gaussian moments meet the moment and weak reproductive-tail requirements. This is a finite-offspring model, not a simulation of every infinite-family law.'
        ],
        'uncertainty': 'Bars are mean +/-1.96 standard errors across eight replicate trajectories per exponent. They are descriptive normal approximations, not exact coverage or bounds on finite-N bias. Times within a replicate share a path; exponent groups use different master seeds.',
        'limitations': 'Installation/diagnostic run only. Endpoint discrepancy includes finite capacity, finite time and generation rounding. It is not a long-time speed estimate and does not prove a theorem or a convergence rate.',
        'reproduce': f'branchingprocess-compare-a --output-dir experiment --source-ref {source_ref}',
        'table': {'columns': [{'key': 'a', 'label': 'Initial exponent'}, {'key': 't', 'label': 'Scaled time'},
                              {'key': 'generation', 'label': 'Generation'}, {'key': 'discrepancy', 'label': 'Mean discrepancy'},
                              {'key': 'half_width', 'label': '1.96 SE half-width'}], 'rows': rows},
        'assets': {'svg': 'initial-exponents.svg', 'alt': 'Six mean endpoint discrepancies, at two scaled times and three initial exponents; vertical bars show descriptive 1.96 standard errors.'},
        'runs': runs,
    }
    if with_svg:
        data['reproduce'] += ' --svg'
        try:
            import matplotlib
            matplotlib.use('Agg')
            import matplotlib.pyplot as plt
        except ImportError as error:
            raise RuntimeError("SVG output needs the optional plots extra: pip install 'branchingprocess-sim[plots]'") from error
        matplotlib.rcParams['svg.hashsalt'] = 'branchingprocess-sim-v1'
        fig, ax = plt.subplots(figsize=(8.4, 4.6), constrained_layout=True)
        for k, a in enumerate([0, 0.5, 1]):
            selected = [r for r in rows if r['a'] == a]
            ax.errorbar([r['t']+(k-1)*0.025 for r in selected],
                        [r['discrepancy'] for r in selected],
                        yerr=[r['half_width'] for r in selected],fmt='o',capsize=4,
                        label=f'initial exponent {a:g}')
        ax.axhline(0,color='0.4',linestyle='--',linewidth=1)
        ax.set(xticks=[0.5,1],xlim=(0.35,1.15),xlabel='scaled observation time',
               ylabel='normalized endpoint discrepancy',
               title='N = 64; eight trajectories per initial exponent')
        ax.grid(axis='y',alpha=0.25)
        ax.legend(loc='best')
        fig.savefig(output/'initial-exponents.svg',metadata={'Date':None,'Description':data['assets']['alt']})
        plt.close(fig)
        data['software']['plotting'] = 'Matplotlib ' + matplotlib.__version__
    else:
        data['assets'].pop('svg')
    (output/'schema.json').write_text(Path(__file__).with_name('experiment.schema.json').read_text(encoding='utf-8'), encoding='utf-8')
    (output/'experiment.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n',encoding='utf-8')
    return data
