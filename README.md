# Borcea variance bounds

For every complex polynomial of degree at least two, every zero has a critical point within the empirical p-variance of the zeros for every real p ≥ 17/10. The variance takes the infimum over all complex centers and counts zeros with multiplicity.

`import Borcea` exports `Borcea.polynomial_seventeenTenths` for an arbitrary complex polynomial and marked zero. `Borcea.seventeenTenthsRange` proves the all-degree statement, and `Borcea.degreeBound_seventeenTenths` specializes it to any n ≥ 2 and p ≥ 17/10. The set of outstanding degrees is empty. [All-degree and polynomial theorems](Borcea/SeventeenTenthsAll.lean) · [Certificate register](Borcea/SeventeenTenthsChecked.lean)

The proof joins the degree certificates to an unbounded theorem starting at degree 20. The separate endpoint target `Borcea.EndpointRangeFrom 180`, for p ≥ 1 and n ≥ 180, remains open in this project. Degrees two and three hold for every p ≥ 1. The project also proves the endpoint for configurations with at most three distinct zeros, for collinear zeros and for centered cocircular zeros in arbitrary degree. [Proof assembly](Borcea/SeventeenTenthsAssembly.lean)

In the finite register, `FiniteOuterPrimitive.lean` proves the complete exterior exclusion at normalized marked radius at least five for degrees 100–159 at 33/20. `QuadraticNormalization.lean` proves the quadratic moment floor for both finite exponents by rescaling and strict Jensen comparison. `SchurDisk.lean` proves the exact reflection test for the absence of roots in a closed unit disk. The large-degree scalar results and the remaining angular and radial restrictions are stated with their hypotheses in the imported modules.

Run the following commands from this directory. The first command downloads the precompiled mathlib dependency cache on a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks the unrestricted degree and exponent quantifiers, verifies that the remaining-degree set is empty, and checks the transitive axiom dependencies of the imported project theorems. Its allowlist contains `propext`, `Classical.choice` and `Quot.sound`. Manuscript corrections and the identity of the source archive are in [MANUSCRIPT_DISCREPANCIES.md](MANUSCRIPT_DISCREPANCIES.md).

## Provenance

Yi Taifeng is the author and responsible maintainer. The definitions and target statements follow the earlier Borcea variance proof checkpoint. This project adapts arguments and certificate material from that checkpoint to verify the all-degree bound at 17/10. [Checkpoint identification and proof notes](MANUSCRIPT_DISCREPANCIES.md)

The proof imports polynomial, matrix and integral lemmas from Teng Zhang’s Lean formalization of the quadratic case at commit `31ab9f78ec58c6c7bd1e8c35ec2e4b1292404b40`. The Lake manifest pins this dependency and mathlib. [Teng Zhang’s formalization](https://github.com/zhangteng2000/Borcea-2-variance-conjecture-Lean-4/tree/31ab9f78ec58c6c7bd1e8c35ec2e4b1292404b40) · [Lean community mathlib](https://github.com/leanprover-community/mathlib4)

GPT-5.6 Sol and GPT-6.2 Astra provided substantial assistance with proof ideas, Lean formalization and manuscript generation. Yi Taifeng verified the accuracy and details of the manuscript and takes full responsibility for its contents. [Manuscript source](paper/borcea-variance.tex)
