import Borcea.SeventeenTenthsAssembly
import Borcea.RefinedStagedSmallBank7.Complete
import Borcea.FastRefinedSmallBank8.Complete
import Borcea.FastRefinedSmallBank9.Complete
import Borcea.FastRefinedSmallBank10.Complete
import Borcea.FastPrunedBank11.Complete
import Borcea.FastPrunedBank12.Complete
import Borcea.FastPrunedBank13.Complete
import Borcea.FastSmallBank14.Complete
import Borcea.FastSmallBank15.Complete
import Borcea.StagedSmallBank16.Complete
import Borcea.FastSmallBank17.Complete
import Borcea.FastSmallBank18.Complete
import Borcea.FastSmallBank19.Complete

namespace Borcea

/-- Assemble the degree certificates and the unbounded range at 17/10. -/
theorem seventeenTenthsRange : SeventeenTenthsRange :=
  seventeenTenthsRange_of_degree_certificates
    (@LowDegreeCover.RefinedStagedSmallBank7.degreeBound)
    (@LowDegreeCover.FastRefinedSmallBank8.degreeBound)
    (@LowDegreeCover.FastRefinedSmallBank9.degreeBound)
    (@LowDegreeCover.FastRefinedSmallBank10.degreeBound)
    (@LowDegreeCover.FastPrunedBank11.degreeBound)
    (@LowDegreeCover.FastPrunedBank12.degreeBound)
    (@LowDegreeCover.FastPrunedBank13.degreeBound)
    (@LowDegreeCover.FastSmallBank14.degreeBound)
    (@LowDegreeCover.FastSmallBank15.degreeBound)
    (@LowDegreeCover.StagedSmallBank16.degreeBound)
    (@LowDegreeCover.FastSmallBank17.degreeBound)
    (@LowDegreeCover.FastSmallBank18.degreeBound)
    (@LowDegreeCover.FastSmallBank19.degreeBound)

theorem degreeBound_seventeenTenths {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := seventeenTenthsRange n p hn hp

/-- Every zero of a complex polynomial of degree at least two has a critical
point within the polynomial's p-variance for every real p ≥ 17/10. -/
theorem polynomial_seventeenTenths {p : ℝ} (hp : 17/10 ≤ p)
    {P : Polynomial ℂ} (hn : 2 ≤ P.natDegree) {a : ℂ} (ha : P.IsRoot a) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧ dist a w ≤ ⨅ c : ℂ,
      ((P.roots.map (fun b => dist b c ^ p)).sum / (P.natDegree : ℝ)) ^ p⁻¹ :=
  polynomial_seventeenTenths_of_range seventeenTenthsRange hp hn ha

end Borcea
