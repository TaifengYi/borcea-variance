# Borcea variance bounds

Let P be a complex polynomial of degree n, and let σ be the least pth mean distance of its zeros from a common complex center, counting multiplicity. Borcea's bound says that every zero of P lies within distance σ of a critical point. This project proves the bound in two ranges.

| Result | Degrees | Real exponents | Public Lean theorem |
| --- | --- | --- | --- |
| Theorem 1 | n ≥ 2 | p ≥ 17/10 | [`Borcea.polynomial_seventeenTenths`](Borcea/SeventeenTenthsAll.lean) |
| Theorem 2 | n ≥ 300 | p ≥ 1 | [`Borcea.polynomial_endpoint_from300`](Borcea/EndpointAllP.lean) |

**Borcea’s variance conjecture below the quadratic exponent** · [Read the paper (PDF)](paper/borcea-variance.pdf) · [LaTeX source](paper/borcea-variance.tex) · [Overleaf project](paper/borcea-variance-overleaf.zip) · [Lean supplement and audit logs (ZIP)](paper/borcea-variance-lean.zip)

`import Borcea` exports `Borcea.polynomial_seventeenTenths` for an arbitrary complex polynomial and marked zero. `Borcea.seventeenTenthsRange` proves the all-degree statement, and `Borcea.degreeBound_seventeenTenths` specializes it to any n ≥ 2 and p ≥ 17/10. The set of outstanding degrees is empty. [All-degree and polynomial theorems](Borcea/SeventeenTenthsAll.lean) · [Certificate register](Borcea/SeventeenTenthsChecked.lean)

The first proof joins the small-degree certificates to an unbounded theorem starting at degree 20. For Theorem 2, the degree-300 argument combines the exclusions in Table 1 of the paper with the uniform result from degree 401. The bound for arbitrary complex polynomials in degrees 4 through 299 and exponents 1 ≤ p < 17/10 remains outside these two theorems. [Degree-300 proof](Borcea/EndpointDegree300.lean) · [Degree-401 proof](Borcea/EndpointDegree401.lean)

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

## Provenance

I am Yi Taifeng, the author and maintainer. I took the definitions and target statements from the earlier Borcea variance proof checkpoint. I adapted its arguments and finite certificates for the all-degree 17/10 proof. For the first-moment result, I combined geometric-median estimates with degree and radius certificates to reach degree 300. [Checkpoint identification and proof notes](MANUSCRIPT_DISCREPANCIES.md)

I used polynomial, matrix and integral lemmas from Teng Zhang’s Lean formalization of the quadratic case. I pinned Zhang’s code at commit `31ab9f78ec58c6c7bd1e8c35ec2e4b1292404b40` and recorded the mathlib revision in the Lake manifest. [Teng Zhang’s formalization](https://github.com/zhangteng2000/Borcea-2-variance-conjecture-Lean-4/tree/31ab9f78ec58c6c7bd1e8c35ec2e4b1292404b40) · [Dependency manifest](lake-manifest.json)

I used GPT-5.6 Sol and GPT-6.2 Astra for substantial assistance with proof development, Lean formalization and writing. My setup gave the models access to Visual Studio Code, Wolfram Alpha and Exa. I verified the manuscript and take responsibility for its contents.
