import Borcea.LowDegreeCoverPhysical
import Borcea.FiniteLogRadius
import Borcea.SupportRational

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

noncomputable def Configuration.meanLog {m : ℕ} (w : Configuration m) :=
  (∑ j, Real.log ‖(w.a:ℂ)-w.critical j‖)/(m:ℝ)

theorem Configuration.meanLog_nonneg {m : ℕ} (w : Configuration m) : 0 ≤ w.meanLog :=
  div_nonneg (Finset.sum_nonneg (fun j _ => Real.log_nonneg (w.far j).le)) (Nat.cast_nonneg _)

/-- The logarithmic lower constraint keeps the full log of the reciprocal
second moment, including points well away from the unit sphere. -/
theorem Configuration.log_constraint {m : ℕ} (hm : 0<m) (w : Configuration m) :
    0 ≤ 2*w.meanLog + Real.log (secondMoment w.q) := by
  let s := secondMoment w.q
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hq (j) : ‖w.q j‖ = ‖(w.a:ℂ)-w.critical j‖⁻¹ := by
    simp [Configuration.q,reciprocalFamily]
  have hd (j) : 0<‖(w.a:ℂ)-w.critical j‖ := zero_lt_one.trans (w.far j)
  have hp (j) : 0<‖w.q j‖ := hq j ▸ inv_pos.mpr (hd j)
  have hsum := sum_sq_eq_card_mul_secondMoment hm w.q
  have hs : 0<s := by
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg ‖w.q j‖)
      (Finset.mem_univ (⟨0,hm⟩ : Fin m))
    have ht := (sq_pos_of_pos (hp ⟨0,hm⟩)).trans_le h
    rw [hsum] at ht
    exact pos_of_mul_pos_right ht hmR.le
  have atom (j) : -2*Real.log ‖(w.a:ℂ)-w.critical j‖-Real.log s ≤ ‖w.q j‖^2/s-1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (hp j)) hs)
    rw [Real.log_div (sq_pos_of_pos (hp j)).ne' hs.ne', Real.log_pow, hq, Real.log_inv] at h
    simpa only [Nat.cast_ofNat, mul_neg, neg_mul, hq j] using h
  have hsummed := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => atom j)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hsum] at hsummed
  change _ ≤ (m:ℝ)*s/s-m at hsummed
  rw [mul_div_cancel_right₀ _ hs.ne',sub_self] at hsummed
  dsimp only [Configuration.meanLog]
  have hrew : (2*((∑ j, Real.log ‖(w.a:ℂ)-w.critical j‖)/(m:ℝ))+Real.log s)*(m:ℝ) =
      2*(∑ j, Real.log ‖(w.a:ℂ)-w.critical j‖)+(m:ℝ)*Real.log s := by
    field_simp [hmR.ne']
  apply nonneg_of_mul_nonneg_left _ hmR
  rw [hrew]
  linarith

def logReject (h : Hint) (c : Cell) (J logS : ℚ) : Bool :=
  decide (h.rule=3 ∧ (J<0 ∨ (0<c.s.hi ∧ Support.logUpperOK c.s.hi logS ∧ 2*J+logS<0)))

theorem logReject_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (h : Hint)
    (c : Cell) (hc : w.inCell c) (J logS : ℚ) (hJ : w.meanLog ≤ J) :
    logReject h c J logS = false := by
  apply decide_eq_false
  rintro ⟨_,hbad | ⟨_,hlog,hbad⟩⟩
  · exact (not_lt_of_ge (w.meanLog_nonneg.trans hJ)) (by exact_mod_cast hbad)
  · have hh := w.log_constraint hm
    have hs : 0 < secondMoment w.q := by
      have hq (j) : 0 < ‖w.q j‖ := by
        simp only [Configuration.q,reciprocalFamily,norm_inv,inv_pos]
        exact zero_lt_one.trans (w.far j)
      have hpos := (sq_pos_of_pos (hq ⟨0,hm⟩)).trans_le
        (Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg ‖w.q j‖) (Finset.mem_univ _))
      rw [sum_sq_eq_card_mul_secondMoment hm] at hpos
      exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
    have hs' := Support.logUpper_sound hlog hs hc.2.2.1.2
    have hb : 2*(J:ℝ)+(logS:ℝ)<0 := by exact_mod_cast hbad
    linarith

end Borcea.LowDegreeCover
