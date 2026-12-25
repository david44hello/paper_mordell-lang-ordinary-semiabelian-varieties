# Comparing the statement

`Challenge.lean` states the paper's main local theorem, `OrdinaryML.Honest.theorem_B_honest` (Theorem B of *Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties*), with its proof left open. It imports only the scheme, formal-group, `p`-adic action, and local-chart definitions from `OrdinaryML.Honest.{Schemes, FormalGroupLaw, PadicAction, LocalDefs}` (no proof modules); those files are hashed in `lean/FROZEN_STATEMENTS_SHA256SUMS`. `comparator.json` lists `OrdinaryML.Honest.theorem_B_honest` and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` builds both sides in a sandbox and checks that the theorem is proved in the library with exactly the challenge's statement and only those axioms.

All supporting lemmas (`OrdinaryML.lemma_2_1`, `OrdinaryML.Honest.formal_equations_of_closed`, and the algebraic steps of §§1–7) and the conditional global reductions (`OrdinaryML.Honest.theorem_A_honest`, `OrdinaryML.Honest.prop_6_1_honest`, `OrdinaryML.lemma_5_1`, `OrdinaryML.lemma_5_2`, `OrdinaryML.lemma_7_1`) remain proved in the `OrdinaryML` library and audited in `lean/CLAIM_MAP.tsv` and `lean/AUDIT.md`.

## How to run

1. Make a new folder. Copy into it `OrdinaryML.lean`, `OrdinaryML/`, `lean-toolchain` and `lake-manifest.json` from `lean/`, and `Challenge.lean`, `comparator.json` and `lakefile.toml` from this folder.
2. In that folder run

       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

   Each run ends with `Your solution is okay!`. The `--paranoid` run also checks the export with further kernels.

## NanoDa 0.4.32

`comparator.json` enables NanoDa, which the comparator runs as the `nanoda_bin` executable found on `PATH`. To name a NanoDa 0.4.32 binary explicitly instead, copy `comparator.json` to `comparator-nanoda.json`, replace the line `"enable_nanoda": true` by

    "external_kernels": {"nanoda": ["/absolute/path/to/nanoda-0.4.32"]}

with the path to your NanoDa 0.4.32 binary, and run the two commands above with `--config=comparator-nanoda.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
