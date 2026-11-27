# Borcea variance bounds

Let P be a complex polynomial of degree n, and let σ be the least pth mean distance of its zeros from a common complex center, counting multiplicity. Borcea's bound says that every zero of P lies within distance σ of a critical point. This project proves the following cases.

| Result | Degrees | Real exponents | Public Lean theorem |
| --- | --- | --- | --- |
| Theorem 1 | n ≥ 2 | p ≥ 17/10 | [`Borcea.polynomial_seventeenTenths`](Borcea/SeventeenTenthsAll.lean) |
| Theorem 2 | n ≥ 300 | p ≥ 1 | [`Borcea.polynomial_endpoint_from300`](Borcea/EndpointAllP.lean) |
| Theorem 3 (at most three distinct zeros) | n ≥ 2 | p ≥ 1 | [`Borcea.polynomial_three_sites`](Borcea/ThreeSites.lean) |

**Borcea’s variance conjecture below the quadratic exponent** · [Read the paper (PDF)](paper/borcea-variance.pdf) · [LaTeX source](paper/borcea-variance.tex) · [Overleaf project](paper/borcea-variance-overleaf.zip) · [Lean supplement and audit logs (ZIP)](paper/borcea-variance-lean.zip)

`import Borcea` exports `Borcea.polynomial_seventeenTenths` for an arbitrary complex polynomial and marked zero. `Borcea.seventeenTenthsRange` proves the all-degree statement, and `Borcea.degreeBound_seventeenTenths` specializes it to any n ≥ 2 and p ≥ 17/10. The set of outstanding degrees is empty. [All-degree and polynomial theorems](Borcea/SeventeenTenthsAll.lean) · [Certificate register](Borcea/SeventeenTenthsChecked.lean)

The paper proves Theorem 1 in degrees 2 and 3 at the first moment, uses the centroid proof in degrees 4 through 299, and applies Theorem 2 from degree 300. The public Lean declaration for Theorem 1 also has an independent proof at 17/10 for the high degrees. The centroid subdivisions contain 1,499,404 terminal regions. The first-moment reduction from degree 6001 splits three bounded degree ranges before its final estimates for all degrees from 30001 onward. The two results leave open the general case in degrees 4 through 299 for 1 ≤ p < 17/10. [Region recount script](verification/count_finite_regions.py) · [Degree-300 proof](Borcea/EndpointDegree300.lean) · [Large-degree reduction](Borcea/EndpointPositiveReduction.lean)

Degrees two and three hold for every p ≥ 1. The project also proves the endpoint for configurations with at most three distinct zeros, for collinear zeros and for centered cocircular zeros in arbitrary degree. [Proof assembly](Borcea/SeventeenTenthsAssembly.lean)

In the finite register, `FiniteOuterPrimitive.lean` proves the complete exterior exclusion at normalized marked radius at least five for degrees 100–159 at 33/20. `QuadraticNormalization.lean` proves the quadratic moment floor for both finite exponents by rescaling and strict Jensen comparison. `SchurDisk.lean` proves the exact reflection test for the absence of roots in a closed unit disk. The large-degree scalar results and the remaining angular and radial restrictions are stated with their hypotheses in the imported modules.

Run the following commands from this directory. The first command downloads the precompiled mathlib dependency cache on a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean CenterTransferCurvature.lean
```

The audit checks both degree and exponent ranges and the transitive axiom dependencies of 133,972 imported project theorems. Its allowlist contains `propext`, `Classical.choice` and `Quot.sound`. The last command separately checks the second derivative that explains the exponent 11/7 in the change of center. [Theorem audit](verification/ManuscriptAudit.log) · [Degree-300 kernel replay](verification/EndpointReplay300.log) · [Curvature proof](CenterTransferCurvature.lean)

For Theorem 3, `lake env lean verification/ThreeSitesAudit.lean` prints the same three axioms. [Theorem 3 audit transcript](verification/ThreeSitesAudit.log)

## Provenance

I am Yi Taifeng, the author and maintainer. I took the definitions and target statements from the earlier Borcea variance proof checkpoint. I adapted its arguments and finite certificates for the all-degree 17/10 proof. For the first-moment result, I combined geometric-median estimates with degree and radius certificates to reach degree 300. [Checkpoint identification and proof notes](MANUSCRIPT_DISCREPANCIES.md)

I used polynomial, matrix and integral lemmas from Teng Zhang’s Lean formalization of the quadratic case. I pinned Zhang’s code at commit `31ab9f78ec58c6c7bd1e8c35ec2e4b1292404b40` and recorded the mathlib revision in the Lake manifest. [Teng Zhang’s formalization](https://github.com/zhangteng2000/Borcea-2-variance-conjecture-Lean-4/tree/31ab9f78ec58c6c7bd1e8c35ec2e4b1292404b40) · [Dependency manifest](lake-manifest.json)

I used GPT-5.6 Sol and GPT-6.2 Astra for substantial assistance with proof development, Lean formalization and writing. My setup gave the models access to Visual Studio Code, Wolfram Alpha and Exa. I verified the manuscript and take responsibility for its contents.
