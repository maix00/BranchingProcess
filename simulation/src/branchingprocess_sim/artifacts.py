"""Portable experiment artifacts: data and a static accessible SVG; no website imports."""
from __future__ import annotations
import html
import json
from pathlib import Path
from . import __version__


def write_comparison(runs: list[dict], output: Path, source_ref: str) -> dict:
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
    colors = ['#14665a', '#8f5620', '#56529b']
    lo = min(r['discrepancy']-r['half_width'] for r in rows)-0.08
    hi = max(r['discrepancy']+r['half_width'] for r in rows)+0.08
    y = lambda v: 305-(v-lo)/(hi-lo)*245
    parts = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 840 410" role="img" aria-labelledby="title desc">',
             '<title id="title">Finite-N endpoint discrepancy across initial exponents</title>',
             '<desc id="desc">'+html.escape(data['assets']['alt'])+'</desc>',
             '<rect width="840" height="410" fill="#fafbf8"/>',
             '<g font-family="sans-serif" font-size="15" fill="#1e3932">',
             '<text x="65" y="30">N = 64; eight trajectories per exponent</text>']
    for i in range(5):
        value = lo+(hi-lo)*i/4
        parts += [f'<path d="M85 {y(value):.2f} H800" stroke="#d6ded9"/>',
                  f'<text x="75" y="{y(value)+5:.2f}" text-anchor="end">{value:.2f}</text>']
    parts += [f'<path d="M85 {y(0):.2f} H800" stroke="#566a62" stroke-dasharray="6 5"/>',
              '<text x="340" y="365">scaled observation time</text>',
              '<text x="23" y="260" transform="rotate(-90 23 260)">normalized endpoint discrepancy</text>']
    for k, a in enumerate([0, 0.5, 1]):
        color = colors[k]
        for row in [r for r in rows if r['a'] == a]:
            x = 250 if row['t'] == 0.5 else 630
            x += (k-1)*36
            upper, lower = y(row['discrepancy']+row['half_width']), y(row['discrepancy']-row['half_width'])
            parts += [f'<path d="M{x} {upper:.2f} V{lower:.2f} M{x-6} {upper:.2f} H{x+6} M{x-6} {lower:.2f} H{x+6}" fill="none" stroke="{color}" stroke-width="2"/>',
                      f'<circle cx="{x}" cy="{y(row["discrepancy"]):.2f}" r="5" fill="{color}"/>']
        parts += [f'<text x="{160+k*230}" y="395" fill="{color}">initial exponent {a:g}</text>']
    parts += ['<text x="250" y="335" text-anchor="middle">0.5</text>',
              '<text x="630" y="335" text-anchor="middle">1.0</text>', '</g></svg>']
    (output/'initial-exponents.svg').write_text(''.join(parts)+'\n',encoding='utf-8')
    (output/'experiment.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n',encoding='utf-8')
    return data
