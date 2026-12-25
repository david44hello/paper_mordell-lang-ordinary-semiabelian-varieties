# Local Mordell–Lang Theorem in Positive Characteristic for Constant Formal Groups over Finite Fields (Theorem B)

Lean 4.35.0 formalization accompanying the paper *Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties* by Dave Goel ([doi:10.5281/zenodo.25449620](https://doi.org/10.5281/zenodo.25449620), version 3: [doi:10.5281/zenodo.25607701](https://doi.org/10.5281/zenodo.25607701)).

The paper has two main theorems: Theorem A (global) and Theorem B (local). This registry entry covers **one of the two main theorems**, namely **Theorem B** (`OrdinaryML.Honest.theorem_B_honest`), proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Theorem A (`OrdinaryML.Honest.theorem_A_honest`) and Proposition 6.1 (`OrdinaryML.Honest.prop_6_1_honest`) remain in the library as partial global reductions that still assume algebraic-geometry foundations, published literature results, and steps of this paper's own proof, and are not compared in this entry.

Theorem B takes a `ConstantFormalChart` over $`R = k[[t]]`$ for a semiabelian variety $`G_{\overline{K}}`$ over $`\overline{K} = \overline{k((t))}`$ with constant $`g`$-dimensional commutative formal group law $`\Phi`$ over a finite field $`k = \mathbb{F}_q`$ of characteristic $`p`$, together with its three explicit formal-chart interface fields (`ConstantFormalChart.emb`, `ConstantFormalChart.emb_injective`, and `ConstantFormalChart.closed_cut_out`). For every finitely generated Frobenius-stable $`\mathbb{Z}_p`$-submodule $`M \subseteq \mathcal{P}(R)`$ and every Zariski-closed subset $`X \subseteq G_{\overline{K}}(\overline{K})`$, the trace of $`X`$ on $`V = \bigcup_{n \ge 0} F^{-n} M`$ is a finite union of translates $`a_i + T_i`$ with $`a_i \in V`$, $`T_i \subseteq V`$, and $`F(T_i) = T_i`$.

What is in this repository:

- [`lean`](lean/README.md): the Lean 4 proofs, comparator challenge (`RegistryChallenge.lean`), and registry metadata (`formalization.yaml`). The page there says what is proved, what is assumed, and what is not in Lean.

## Check it

```bash
cd lean
bash scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
