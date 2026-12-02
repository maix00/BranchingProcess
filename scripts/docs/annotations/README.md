# Static proof-annotation renderer

This module is independent of BranchingProcess, Lean, KaTeX, filesystem access,
and browser JavaScript. It consumes the schema at
`docs/proofs/schemas/proof-annotations.schema.json`. The host supplies escaping,
TeX rendering and prose rendering callbacks. Source revision and declaration
identity are data, not global state.

```js
const renderer = createAnnotationRenderer(document, {
  renderMath, renderText, escapeHtml, prefix: 'proof-a'
});
const chips = renderer.links(['entrance-growth']);
const glossary = renderer.glossary(['entrance-growth']);
```

Each entry names an explicit unique scope and a list of symbols. The same TeX
symbol in two entries is allowed: it links to two different targets. Different
proof prefixes prevent collisions if a host renders multiple proofs on a page.
Meaning, constraints, choice order and motivation may be null for `pending` or
`unknown`; the renderer displays the missing-review state. `source-reviewed`
requires all four explanations, but never means that a compiler checked prose
semantics. Step, lemma, source and figure references are typed data links.

The BranchingProcess adapter is `annotationContext` in
`scripts/build-proof-pages.mjs`; its mathematical content lives exclusively in
`docs/proofs`. It exports one `annotations.json` beside each proof page. The same
renderer is exercised on both the endpoint convergence proof and the speed proof,
plus the single-root proof. Native anchors support click and keyboard navigation;
glossary text is visible without scripts or a hidden disclosure ancestor.

Run `node --test scripts/docs/annotations/render.test.mjs` after the site build.
Tests cover same-letter/different-scope behavior, namespaced proof targets,
unknown review states, missing mappings and the two real proof manifests.

No upstream fork is needed: the inspected MerLean component extracts lexical
source identity, not parameter meaning; no ready parameter-annotation extension
API was established. This generic interface is an independent host adapter. It
continues to reuse the pinned MerLean census and KaTeX through the host, without
claiming that either upstream automatically generated these explanations.
