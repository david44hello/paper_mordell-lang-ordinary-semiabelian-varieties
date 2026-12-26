# Comparing the statements

The three targets in `Challenge.lean` are `OrdinaryML.Honest.theorem_B_honest`, `OrdinaryML.Honest.prop_6_1_honest` and `OrdinaryML.Honest.theorem_A_honest`. The global results include geometric, arithmetic and literature hypotheses. See the [proof guide](../lean/WHAT_TO_READ.md) for their scope.

The challenge imports the shared definitions and their supporting lemmas. It leaves the three proofs open. The library provides the proofs in `LocalScheme.lean` and `SchemeWorld.lean`. Comparator checks agreement with the challenge and permits only `propext`, `Classical.choice` and `Quot.sound`. These checks do not prove the assumed background theorems.

## How to run

1. Make a new folder. Copy into it `OrdinaryML.lean`, `OrdinaryML/`, `lean-toolchain` and `lake-manifest.json` from `lean/`, and `Challenge.lean`, `comparator.json` and `lakefile.toml` from this folder.
2. In that folder run

       export PATH="$(lean --print-prefix)/bin:$PATH"
       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

   Each run ends with `Your solution is okay!`. The `--paranoid` run also checks the export with further kernels.

## NanoDa 0.4.32

`comparator.json` enables NanoDa. The standard run used the checker bundled with Lean 4.35.0. For the paranoid run we put the directory containing nanoda 0.4.32 first on `PATH` and verified the selected `nanoda_bin` executable. To specify this executable in a configuration file instead, copy `comparator.json` to `comparator-nanoda.json`, replace the line `"enable_nanoda": true` by

    "external_kernels": {"nanoda": ["/absolute/path/to/nanoda-0.4.32"]}

with the path to your NanoDa 0.4.32 binary, and run the two commands above with `--config=comparator-nanoda.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
