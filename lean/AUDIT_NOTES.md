# Audit notes

Notes on the sources of the inputs, where a printed statement needs a qualification.

- Chai and Oort, *Moduli of abelian varieties and p-divisible groups*, Clay Math. Proc. 8 (2009), §10.6, p. 524. The general formula printed there for the rank of the p^n-torsion is contradicted by the multiplicative example that follows it. The interfaces use only the first-level case n = 1, which is correct: in `LocalWitness.rank_kerP`, the rank of ker [p] on the formal p-divisible group is p^(t+g). The paper itself does not rely on that formula.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
