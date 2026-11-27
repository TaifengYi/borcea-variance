import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Borcea

/-- A quadratic coefficient in this disk has a square root that keeps the
translated Gaussian ray inside the sector used for the Laplace estimate. -/
theorem endpoint_wide_gaussian_sector_geometry (c L : ℂ) (hc : 54/100 ≤ c.re)
    (hn : ‖c‖ ≤ 1) (hL : 0 ≤ L.re) :
    ∃ w : ℂ, w^2=c ∧ w ≠ 0 ∧ ‖w‖ ≤ 1 ∧
      ∀ t : ℝ, 0 ≤ t → -(11/20)*|(L/w+w*(t:ℂ)).im| ≤ (L/w+w*(t:ℂ)).re := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  obtain ⟨w,hw,hwre⟩ : ∃ w : ℂ, w^2=c ∧ 0 ≤ w.re := by
    by_cases h : 0 ≤ v.re
    · exact ⟨v,hv,h⟩
    · exact ⟨-v,by simpa using hv,by simpa using (neg_nonneg.mpr (le_of_not_ge h))⟩
  have hnr := congrArg norm hw
  rw [norm_pow] at hnr
  have hn2 := hnr.trans_le hn
  have hn1 : ‖w‖ ≤ 1 := by nlinarith only [hn2,sq_nonneg (‖w‖-1)]
  have hs := congrArg Complex.re hw
  simp only [sq,Complex.mul_re] at hs
  have hsum : w.re*w.re+w.im*w.im ≤ 1 := by simpa only [Complex.sq_norm,Complex.normSq_apply] using hn2
  have hr : 0 < w.re := by
    by_contra! h
    have he := le_antisymm h hwre
    rw [he] at hs
    nlinarith only [hs,hc,sq_nonneg w.im]
  have hi : 20*|w.im| ≤ 11*w.re := by
    by_contra! h
    have hh := mul_self_lt_mul_self (by positivity) h
    nlinarith only [hh,sq_abs w.im,hc,hs,hsum]
  have hw0 : w ≠ 0 := by intro e; simp [e] at hr
  refine ⟨w,hw,hw0,hn1,?_⟩
  intro t ht
  let z := L/w+w*(t:ℂ)
  have he : w*z=L+c*(t:ℂ) := by dsimp [z]; rw [← hw]; field_simp
  have hpos : 0 ≤ (w*z).re := by
    rw [he]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact add_nonneg hL (mul_nonneg (by linarith) ht)
  have hprod := (neg_abs_le (w.im*z.im))
  rw [abs_mul] at hprod
  rw [Complex.mul_re] at hpos
  change -(11/20)*|z.im| ≤ z.re
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith only [hpos,hprod,mul_le_mul_of_nonneg_right hi (abs_nonneg z.im)]

end Borcea
