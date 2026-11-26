import Borcea.ExponentRange
import Borcea.Variance
import Borcea.SeventeenTenthsFinite
import Borcea.Cubic
import Borcea.QuarticScalarData.Complete
import Borcea.SmallDegreeClosureFive
import Borcea.SmallDegreeClosureSix
import Borcea.FastSmallBank20.Complete
import Borcea.StagedSmallBank21.Complete
import Borcea.StagedSmallBank22.Complete
import Borcea.StagedSmallBank23.Complete
import Borcea.MiddlePanelsRange

namespace Borcea

/-- The certificates for degrees 20 through 37 join the unbounded range from 38. -/
theorem degreeBound_seventeenTenths_from20 {n : ℕ} (hn : 20 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  by_cases high : 38 ≤ n
  · exact degreeBound_seventeenTenths_from38 high hp
  by_cases middle : 24 ≤ n
  · exact LowDegreeCover.MiddlePanels.degreeBound_range middle (by omega) hp
  have upper : n ≤ 23 := by omega
  interval_cases n
  · exact LowDegreeCover.FastSmallBank20.degreeBound hp
  · exact LowDegreeCover.StagedSmallBank21.degreeBound hp
  · exact LowDegreeCover.StagedSmallBank22.degreeBound hp
  · exact LowDegreeCover.StagedSmallBank23.degreeBound hp

/-- Apply the all-degree bound to a marked zero of a complex polynomial. -/
theorem polynomial_seventeenTenths_of_range (h : SeventeenTenthsRange) {p : ℝ}
    (hp : 17/10 ≤ p) {P : Polynomial ℂ} (hn : 2 ≤ P.natDegree) {a : ℂ} (ha : P.IsRoot a) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧ dist a w ≤ ⨅ c : ℂ,
      ((P.roots.map (fun b => dist b c ^ p)).sum / (P.natDegree : ℝ)) ^ p⁻¹ := by
  have hP : P ≠ 0 := by
    intro he
    simp [he] at hn
  exact DegreeBound.polynomial ((by norm_num : (0 : ℝ) < 17/10).trans_le hp) hP
    (h P.natDegree p hn hp) ha

/-- Join finite-degree polynomial theorems to the unbounded 17/10 result. -/
theorem seventeenTenthsRange_of_degree_certificates
    (h7 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 7 p)
    (h8 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 8 p)
    (h9 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 9 p)
    (h10 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 10 p)
    (h11 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 11 p)
    (h12 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 12 p)
    (h13 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 13 p)
    (h14 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 14 p)
    (h15 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 15 p)
    (h16 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 16 p)
    (h17 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 17 p)
    (h18 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 18 p)
    (h19 : ∀ {p : ℝ}, 17/10 ≤ p → DegreeBound 19 p)
    : SeventeenTenthsRange := by
  intro n p hn hp
  by_cases large : 20 ≤ n
  · exact degreeBound_seventeenTenths_from20 large hp
  have upper : n ≤ 19 := by omega
  have one : (1 : ℝ) ≤ p := (by norm_num : (1 : ℝ) ≤ 17/10).trans hp
  interval_cases n
  · exact degreeBound_two_endpoint.mono zero_lt_one one
  · exact degreeBound_three_endpoint.mono zero_lt_one one
  · exact LowDegreeCover.QuarticScalar.degree_four hp
  · exact degreeBound_five_seventeenTenths hp
  · exact degreeBound_six_seventeenTenths hp
  · exact h7 hp
  · exact h8 hp
  · exact h9 hp
  · exact h10 hp
  · exact h11 hp
  · exact h12 hp
  · exact h13 hp
  · exact h14 hp
  · exact h15 hp
  · exact h16 hp
  · exact h17 hp
  · exact h18 hp
  · exact h19 hp

end Borcea
