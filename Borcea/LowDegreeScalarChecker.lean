import Borcea.LowDegreeCoefficientBounds

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

def scalarLeaf (m : ℕ) (c : Cell) (code : ℕ) (U V J logS : ℚ) : Bool :=
  let b := c.box
  let R := realFloor b V J
  let H := phaseFloor b V R
  match code with
  | 1 => decide (0≤b.al ∧ b.al^2>(m:ℚ)*U) || b.rejects V
  | 3 => logReject ⟨3⟩ c J logS
  | 4 | 5 => b.rejects V
  | 7 => decide (b.rh<R)
  | 11 => decide (0≤b.al ∧ 0≤b.rl ∧ coefficientAt m b c.m.hi V H < 1)
  | 15 => b.radialRejects m
  | 16 => decide (0≤b.al ∧ 0≤b.rl) && b.rejectsSignedCoefficient m c.m.hi V H
  | 23 => decide (m≤12 ∧ (99999:ℚ)/100000≤c.r.lo)
  | _ => false

theorem scalarLeaf_sound {m : ℕ} (hm : 3≤m) (w : Configuration m)
    (c : Cell) (code : ℕ) (hw : w.inCell c) {U V J logS : ℚ}
    (hmark : w.a^2 ≤ (m:ℝ)*(U:ℝ)) (hV : secondMoment w.critical ≤ V) (hJ : w.meanLog ≤ J) :
    scalarLeaf m c code U V J logS = false := by
  have hm0 : 0<m := by omega
  have hb := Cell.box_contains hw
  have hr := realFloor_sound hm0 w c hw hV hJ
  have hfeas := feasible_of_critical_family hm0 w.a w.nonneg w.critical w.centered
    (fun j => (w.far j).le) hV
  have hf := box_sound hfeas hb
  unfold scalarLeaf
  split <;> dsimp only
  · rw [hf,Bool.or_false]
    apply decide_eq_false
    rintro ⟨hal,hn⟩
    have hh := pow_le_pow_left₀ (by exact_mod_cast hal : 0≤(c.box.al:ℝ)) hb.1 2
    exact (not_lt_of_ge (hh.trans hmark)) (by exact_mod_cast hn)
  · exact logReject_sound hm0 w _ c hw _ _ hJ
  · exact hf
  · exact hf
  · apply decide_eq_false
    exact fun he => (not_lt_of_ge (hr.trans ((Complex.re_le_norm _).trans hb.2.2.2.1)))
      (by exact_mod_cast he)
  · apply decide_eq_false
    rintro ⟨hal,hrl,h⟩
    exact (not_lt_of_ge (coefficientAt_sound (by omega) w c hw hV (phaseFloor_sound hm0 w c hw hV hr hal hrl) hal hrl)) h
  · exact radial_box_sound hm0 w.a w.nonneg w.critical w.centered (fun j => (w.far j).le) _ hb
  · by_cases hdom : 0≤c.box.al ∧ 0≤c.box.rl
    · have hH := phaseFloor_sound hm0 w c hw hV hr hdom.1 hdom.2
      simpa [hdom] using
        (signed_coefficient_box_sound (by omega) w.z w.mark w.atMark w.simple w.critical
          w.enumeration w.centered w.far hb hw.2.2.2.2 hV hH)
    · simp [hdom]
  · apply decide_eq_false
    rintro ⟨hm12,hbound⟩
    have small := basicLeaf_sound hm hm12 w ⟨23⟩ c hw V hV
    change decide ((99999:ℚ)/100000≤c.r.lo) = false at small
    exact (of_decide_eq_false small) hbound

end Borcea.LowDegreeCover
