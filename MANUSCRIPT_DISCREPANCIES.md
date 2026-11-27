# Manuscript discrepancies

I used the archive `Borcea_variance_proof_checkpoint.zip` as source material for the two bounds. Its SHA-256 digest is `b1ef968813c4e4a093af7bd128a310ad92dec18820e4369b84dd072e6aec8080`. The section “All degrees at 33/20” in its `STATE.md` describes the earlier exponent register. I record below how I handled specific differences between the checkpoint and the formalization. Paths beginning with `modules/` or `Borcea_Lean/` refer to the historical source collection.

## Degree 149 at radii 5.4 to 6

The degree-149 summary says the all-angle radial calculation reaches 5.4 and joins the inherited exterior theorem. State both steps in that join. The inherited v17 finite certificate covers the closed interval [5.4, 6]. The all-degree exterior theorem applies from 6 onward. Its proof also uses finite checks on subregions between radii 6 and 8. Here radius is measured from a geometric median in units of first variance. See `modules/current/degree149/README.md`, `modules/radial149/README.md` and `modules/baseline_aca7e05183/radius_six.tex`.

## Degree 160–164 replay

Use the corrected radial replay wrapper in `modules/corrected_prior_radial`. The checkpoint records a stray closing parenthesis in its predecessor. The degree-150 chain pins the baseline archive beginning `aca7e05183`, expanded in `modules/baseline_aca7e05183`. The separately supplied baseline has a different digest. The mapping is recorded in `Borcea_Lean/ARCHIVES.tsv`.

## Quadratic moment floor in the finite-exponent proof

The finite-exponent manuscript fixes the nearest critical distance to one. An alternative normalization proves the ordinary mean-square floor without using the quadratic variance theorem. For (1 ≤ p < 2), first obtain strict trial cost and strict unit-disk separation. If the ordinary mean square (U) is below one, dilate the centroid-centered roots by (1/√U). Strict power-mean comparison gives strict trial cost at the centroid. Equal ordinary moduli give a centered cocircular configuration, for which the marked inequality holds directly. The resulting tuple satisfies (U ≥ 1) and all critical distances exceed one. The nearest distance can exceed one after dilation. Use this version in steps whose hypotheses require only unit-disk separation. See `Borcea/QuadraticNormalization.lean` and `Borcea/Cocircular.lean`.

## Five-thirds register beyond degree 159

The supplied five-thirds register covers degrees 11–159. Joining to an endpoint theorem at degree 180 also requires degrees 160–179. A new run of the unmodified native checker accepted all 20 degrees, with 24,632 terminal boxes and maximum depth 28. A separately compiled instrumented checker reproduced the summary lines. The compiler invocation, program hashes and per-degree results are in [the supplemental native register](certificates/five-thirds-160-179.txt). Kernel certification of this extension is pending.
