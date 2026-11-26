import Borcea.Definitions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The degree-three specialization of the apolarity argument in
`modules/original/Borcea_Variance_Proof.tex`, section “The exact endpoint for
three distinct roots”. The quadratic disk lemma is proved here. -/

namespace Borcea

open ComplexConjugate

private lemma disk_inversion {R : ℝ} {h z : ℂ} (hR : 0 < R) (hh : ‖h‖ < R)
    (hz : z ≠ h) :
    ‖((R : ℂ)^2 - conj h * z) / (z - h)‖ < R ↔ R < ‖z‖ := by
  have he : Complex.normSq ((R : ℂ)^2 - conj h * z) -
      R^2 * Complex.normSq (z-h) =
      (R^2 - Complex.normSq h) * (R^2 - Complex.normSq z) := by
    simp [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  simp only [Complex.normSq_eq_norm_sq] at he
  have hd : 0 < ‖z-h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hpos : 0 < R^2 - ‖h‖^2 := by nlinarith [norm_nonneg h]
  rw [norm_div, div_lt_iff₀ hd, ← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
  rw [mul_pow]
  constructor
  · intro ht
    have hs : R^2 - ‖z‖^2 < 0 := by
      by_contra! hn
      linarith [mul_nonneg hpos.le hn]
    nlinarith [norm_nonneg z]
  · intro ht
    have hs : R^2 - ‖z‖^2 < 0 := by nlinarith
    linarith [mul_neg_of_pos_of_neg hpos hs]

/-- For two apolar monic quadratics, a closed disk about zero containing
both zeros of one contains at least one zero of the other. -/
theorem quadratic_apolar_disk {u v h k : ℂ} {r : ℝ} (hh : ‖h‖ ≤ r) (hk : ‖k‖ ≤ r)
    (hpol : 2*u*v - (h+k)*(u+v) + 2*h*k = 0) : ‖u‖ ≤ r ∨ ‖v‖ ≤ r := by
  by_contra! hfail
  obtain ⟨R, hr, hR⟩ := exists_between (lt_min hfail.1 hfail.2)
  have hhR := hh.trans_lt hr
  have hkR := hk.trans_lt hr
  have hR0 := (norm_nonneg h).trans_lt hhR
  have huR := hR.trans_le (min_le_left _ _)
  have hvR := hR.trans_le (min_le_right _ _)
  have hu : u ≠ h := fun e => (ne_of_lt (hhR.trans huR)) (congrArg norm e.symm)
  have hv : v ≠ h := fun e => (ne_of_lt (hhR.trans hvR)) (congrArg norm e.symm)
  have hkh : k ≠ h := by
    intro heq
    subst k
    have he : (u-h)*(v-h) = 0 := by linear_combination hpol/2
    exact (mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)) he
  let f := fun z : ℂ => ((R : ℂ)^2 - conj h*z)/(z-h)
  have hav : f k + f k = f u + f v := by
    dsimp [f]
    field_simp [sub_ne_zero.mpr hu, sub_ne_zero.mpr hv, sub_ne_zero.mpr hkh]
    linear_combination ((R : ℂ)^2 - conj h*h) * hpol
  have ht := norm_add_le (f u) (f v)
  rw [← hav, ← two_mul, norm_mul] at ht
  have hau : ‖f u‖ < R := (disk_inversion hR0 hhR hu).mpr huR
  have hav' : ‖f v‖ < R := (disk_inversion hR0 hhR hv).mpr hvR
  have hak : ‖f k‖ < R := by norm_num at ht; linarith
  exact (not_lt.mpr hkR.le) ((disk_inversion hR0 hhR hkh).mp hak)

private lemma cubic_mark (a b c d : ℂ) : ∃ w : ℂ,
    (w-a)*(w-b) + (w-b)*(w-c) + (w-c)*(w-a) = 0 ∧
    dist a w ≤ (dist a d + dist b d + dist c d) / 3 := by
  let B := b-a
  let C := c-a
  let q : ℂ := ⟨1/2, Real.sqrt 3 / 2⟩
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hq : q*(1-q) = 1 := by
    apply Complex.ext <;>
      simp [q, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hnq : ‖q‖ = 1 := by
    have := Complex.normSq_eq_norm_sq q
    simp [q, Complex.normSq_apply] at this
    nlinarith [norm_nonneg q]
  have hnq' : ‖1-q‖ = 1 := by simpa [norm_mul, hnq] using congrArg norm hq
  let h := (1-q)*B + q*C
  let k := q*B + (1-q)*C
  let r := dist a d + dist b d + dist c d
  have bound (s t : ℂ) (hs : ‖s‖=1) (ht : ‖t‖=1) (hst : s+t=1) :
      ‖s*B+t*C‖ ≤ r := by
    have he : s*B+t*C = (d-a) + s*(b-d) + t*(c-d) := by
      dsimp [B,C]
      linear_combination (d-a)*hst
    rw [he]
    grw [norm_add_le, norm_add_le, norm_mul, norm_mul]
    simp [hs, ht, r, dist_eq_norm, norm_sub_rev (a := d) (b := a)]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (B^2-B*C+C^2) (by decide : 0 < 2)
  let u := B+C+x
  let v := B+C-x
  have hpol : 2*u*v - (h+k)*(u+v) + 2*h*k = 0 := by
    dsimp [u,v,h,k]
    linear_combination -2*hx + 2*(B-C)^2*hq
  have hdisc := quadratic_apolar_disk (bound _ _ hnq' hnq (by ring))
    (bound _ _ hnq hnq' (by ring)) hpol
  have crit (y : ℂ) (hy : y^2 - 2*(B+C)*y + 3*B*C=0) (hys : ‖y‖≤r) :
      ∃ w : ℂ, (w-a)*(w-b) + (w-b)*(w-c) + (w-c)*(w-a) = 0 ∧
        dist a w ≤ r / 3 := by
    refine ⟨a+y/3, ?_, ?_⟩
    · dsimp [B,C] at hy
      linear_combination hy/3
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_div]
      norm_num
      linarith
  rcases hdisc with hu | hv
  · apply crit u _ hu
    dsimp [u]
    linear_combination hx
  · apply crit v _ hv
    dsimp [v]
    linear_combination hx

/-- Every complex cubic satisfies the endpoint inequality, including cubics
with coincident zeros. -/
theorem degreeBound_three_endpoint : DegreeBound 3 1 := by
  intro z i d
  have use_mark (a b c : ℂ)
      (hp : ∀ w, (rootPoly z).derivative.eval w =
        (w-a)*(w-b) + (w-b)*(w-c) + (w-c)*(w-a))
      (hcost : ∑ j, dist (z j) d = dist a d + dist b d + dist c d) :
      ∃ w, (rootPoly z).derivative.eval w = 0 ∧
        dist a w ≤ (∑ j, dist (z j) d) / 3 := by
    obtain ⟨w, hw, hc⟩ := cubic_mark a b c d
    exact ⟨w, (hp w).trans hw, hcost.symm ▸ hc⟩
  simp only [Real.rpow_one, Nat.cast_ofNat]
  fin_cases i
  · apply use_mark (z 0) (z 1) (z 2)
    · intro w; simp [rootPoly, Fin.prod_univ_succ, Polynomial.derivative_mul]; ring
    · simp [Fin.sum_univ_succ]; ring
  · apply use_mark (z 1) (z 0) (z 2)
    · intro w; simp [rootPoly, Fin.prod_univ_succ, Polynomial.derivative_mul]; ring
    · simp [Fin.sum_univ_succ]; ring
  · apply use_mark (z 2) (z 0) (z 1)
    · intro w; simp [rootPoly, Fin.prod_univ_succ, Polynomial.derivative_mul]; ring
    · simp [Fin.sum_univ_succ]; ring

end Borcea
