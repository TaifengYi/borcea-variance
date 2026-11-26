import Borcea.AngularProbe
import Borcea.MedianProduct
import Borcea.Normalization
import Borcea.LargeDegree

/-! The full-polynomial Gaussian probe disk in normalized median coordinates,
using the scalar inequality on the disk of radius `6/25`. -/

namespace Borcea

open Metric Set
open scoped ComplexConjugate

/-- The full monic root polynomial satisfies a Gaussian bound on a complex
disk about an ordinary geometric median of mean radius one. -/
theorem normalized_gaussian_disk {n : ℕ} (z : Fin n → ℂ)
    (hs : ∑ j, ‖z j‖ = n) (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (w : ℂ) (hw : ‖w‖ ≤ 6/25) :
    ‖(rootPoly z).eval w‖ ≤ Real.exp ((n:ℝ)*‖w‖^2/2) := by
  classical
  obtain ⟨u,hu,huw⟩ := exists_rotating_unit w
  let y := fun j => u*z j
  have hune : u ≠ 0 := by intro he; simp [he] at hu
  have hy (j) : ‖y j‖ = ‖z j‖ := by simp [y,hu]
  have hd (j) (c : ℂ) : ‖y j-c‖ = dist (z j) (c/u) := by
    rw [show y j-c = u*(z j-c/u) by dsimp [y]; field_simp,norm_mul,hu,
      one_mul,dist_eq_norm]
  obtain ⟨x,hx,hproj,hxsum⟩ := median_directions y (by
    intro c; simpa only [hy,hd] using hm (c/u))
  have hbound := median_product_real_mark Finset.univ y x (t:=1) (v:=0) (by norm_num)
    (norm_nonneg w) (by simpa using hw) (by norm_num) (fun j _ => hx j)
    (fun j _ => by
      by_cases hj : y j=0
      · simp [hj]
      · rw [hproj j hj,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hj)])
    (by simpa [hy] using hs) (by simpa using hxsum)
  have hdist (j) : dist (‖w‖:ℂ) (y j) = ‖w-z j‖ := by
    rw [← huw,dist_eq_norm,show u*w-y j=u*(w-z j) by dsimp [y]; ring,norm_mul,hu,one_mul]
  simp only [hdist, one_pow, mul_zero, sub_zero,Finset.card_univ,Fintype.card_fin] at hbound
  have hP : ‖(rootPoly z).eval w‖ = ∏ j, ‖w-z j‖ := by
    simp [rootPoly,Polynomial.eval_prod,norm_prod]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖w‖^2)
    (show 1+‖w‖^2 ≤ Real.exp (‖w‖^2) by linarith [Real.add_one_le_exp (‖w‖^2)]) n
  have hid : (Real.exp (‖w‖^2))^n = (Real.exp ((n:ℝ)*‖w‖^2/2))^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num; ring
  rw [hid] at hpow
  rw [hP]
  nlinarith only [hbound,hpow,Real.exp_pos ((n:ℝ)*‖w‖^2/2)]

/-- Applying Schwarz–Pick to the actual normalized polynomial and its
Gaussian tilt at an arbitrary complex center inside the disk. -/
theorem normalized_gaussian_derivative {n : ℕ} (z : Fin n → ℂ)
    (hs : ∑ j, ‖z j‖ = n) (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (w A B : ℂ) {r : ℝ} (hr : 0 < r) (hw : ‖w‖+r ≤ 6/25) :
    ‖A*(rootPoly z).eval w+B*(rootPoly z).derivative.eval w‖ ≤
      Real.exp ((n:ℝ)*(‖w‖^2+r^2)/2) * probePick ‖A+B*((n:ℂ)*conj w)‖ (‖B‖/r) := by
  apply tilted_polynomial_probe (rootPoly z) w ((n:ℂ)*conj w) A B (Real.exp_pos _) hr
  intro t ht
  have ht' : ‖t‖ < r := by simpa using (mem_ball.mp ht)
  have hwt := (norm_add_le w t).trans ((add_le_add_right ht'.le _).trans hw)
  have h := normalized_gaussian_disk z hs hm (w+t) hwt
  rw [norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hid : ‖w+t‖^2 = ‖w‖^2+‖t‖^2+2*(conj w*t).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  rw [hid,mul_assoc,Complex.neg_re,Complex.mul_re (n:ℂ),Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht'.le 2)
    (Nat.cast_nonneg (α:=ℝ) n)]

/-- A signed fourth-order probe that satisfies the numerical comparison
certifies a critical point in the unit disk about `a`. Both sides of the
comparison are evaluated from the normalized data. -/
theorem critical_in_disk_of_gaussian_probe {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (hs : ∑ j, ‖z j‖ = n) (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    (a v : ℂ) {r : ℝ} (hr : 0 < r) (hv : ‖v‖ < 1) (hw : ‖a-v‖+r ≤ 6/25)
    (htest :
      let C := (rootPoly z).derivative.roots
      let cap := (C.map (fun ξ => let u := v/(a-ξ)
                                  (u+u^2/2+u^3/3+u^4/4).re)).sum +
        (C.card:ℝ)*(‖v‖^5/(5*(1-‖v‖)))
      (Real.exp ((n:ℝ)*(‖a-v‖^2+r^2)/2)*probePick ‖(n:ℂ)*conj (a-v)‖ (1/r)) *
        Real.exp cap ≤ n) :
    ∃ ξ, (rootPoly z).derivative.eval ξ=0 ∧ dist a ξ ≤ 1 := by
  classical
  by_contra! hsep
  let D := (rootPoly z).derivative
  have hDa : D.eval a ≠ 0 := fun h => by have hh := hsep a h; rw [dist_self] at hh; linarith
  have hDv : D.eval (a-v) ≠ 0 := by
    intro hzero
    have hh := hsep (a-v) hzero
    rw [dist_eq_norm,sub_sub_cancel] at hh
    exact (hv.trans hh).false
  have hlog := log_probe_polynomial D a v hDa
    (fun ξ hξ => (hsep ξ (Polynomial.isRoot_of_mem_roots hξ)).le) hv
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub,Real.exp_log (norm_pos_iff.mpr hDa),Real.exp_log (norm_pos_iff.mpr hDv),
    div_le_iff₀ (norm_pos_iff.mpr hDv)] at he
  have hup := normalized_gaussian_derivative z hs hm (a-v) 0 1 hr hw
  simp only [zero_mul,one_mul,zero_add,norm_one] at hup
  have hd : ‖D.eval a‖ ≤ n := he.trans (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le).trans htest)
  obtain ⟨ξ,hξ,hclose⟩ := critical_in_disk_of_derivative_bound hn z a (by norm_num : (0:ℝ)≤1)
    (by simpa using hd)
  exact (hsep ξ hξ).not_ge hclose

end Borcea
