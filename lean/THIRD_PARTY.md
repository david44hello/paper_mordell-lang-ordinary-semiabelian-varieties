# Third-Party Attributions

The Lean 4 formalization in `lean/OrdinaryML/Honest/` and `lean/RegistryChallenge.lean` adapts small definitional patterns from the following Apache-2.0-licensed Lean 4 libraries (each cited inline in the corresponding module header):

1. **`lsernau/abc-lean`** (Apache License, Version 2.0):
   - Definitions `GroupScheme`, `AbelianVariety`, `GroupScheme.splitTorus`, `GroupScheme.IsTorus`, and `GroupScheme.IsSemiabelian` adapted in `OrdinaryML/Honest/RegistryDefs.lean` and `RegistryChallenge.lean`.
2. **`google-deepmind/formal-papers`** (Apache License, Version 2.0):
   - The `p`-rank definition pattern `AbelianVariety.pRank` (via `Module.finrank (ZMod p)` on `p`-torsion over an algebraically closed field) adapted in `OrdinaryML/Honest/Schemes.lean`.
3. **`LeanPool/lean-pool` — `ChabautyColeman.FormalGroupLaw`** (Copyright (c) 2026 Michael Stoll; Apache License, Version 2.0):
   - The multidimensional commutative formal group law structure `FormalGroupLaw` and substitution-family helpers (`assocLeftFam`, `assocRightFam`, `hasSubst_*`) adapted in `OrdinaryML/Honest/RegistryDefs.lean` and `RegistryChallenge.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
