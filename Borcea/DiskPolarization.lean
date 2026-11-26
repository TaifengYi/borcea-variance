import BorceaVariance.CriticalPoints
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The closed-disk polarization step for the large reciprocal variables in
the finite beta integral. A reciprocal change of variables sends the exterior
of a disk to a convex disk or half-plane, including boundary evaluation points. -/

namespace Borcea

open Polynomial

private theorem disk_inverse_identity (R : ℝ) (u x : ℂ) (hx : u-x ≠ 0) :
    let q := (u-x)⁻¹
    (R^2-‖u‖^2)*‖q‖^2+2*(u*q).re-1=(R^2-‖x‖^2)*‖q‖^2 := by
  let q := (u-x)⁻¹
  change (R^2-‖u‖^2)*‖q‖^2+2*(u*q).re-1=(R^2-‖x‖^2)*‖q‖^2
  have he : u*q-1=x*q := by dsimp [q]; field_simp; ring
  have h := congrArg Complex.normSq he
  rw [Complex.normSq_sub,Complex.normSq_mul, Complex.normSq_mul] at h
  simp only [map_one,mul_one,Complex.normSq_eq_norm_sq] at h
  linarith

private theorem external_inverse_mean {k m : ℕ} (hkm : k ≤ m) (hm : 0 < m)
    (ξ : Fin k → ℂ) {u w : ℂ} {R : ℝ} (hu : ‖u‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hfar : ∀ j, R < ‖ξ j‖) (hne : u-w ≠ 0) :
    (∑ j, (u-ξ j)⁻¹) ≠ (m:ℂ)*(u-w)⁻¹ := by
  intro hsum
  let q (j : Fin k) := (u-ξ j)⁻¹
  let v := (u-w)⁻¹
  let A := R^2-‖u‖^2
  have hR := (norm_nonneg u).trans hu
  have hA : 0 ≤ A := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg u) hu 2)
  have hv : 1 ≤ A*‖v‖^2+2*(u*v).re := by
    have he := disk_inverse_identity R u w hne
    change A*‖v‖^2+2*(u*v).re-1=(R^2-‖w‖^2)*‖v‖^2 at he
    linarith only [he,mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw 2)) (sq_nonneg ‖v‖)]
  have hp (j : Fin k) : A*‖q j‖^2+2*(u*q j).re < 1 := by
    have hn : u-ξ j ≠ 0 := sub_ne_zero.mpr (fun h => (hfar j).not_ge (h ▸ hu))
    have he := disk_inverse_identity R u (ξ j) hn
    change A*‖q j‖^2+2*(u*q j).re-1=(R^2-‖ξ j‖^2)*‖q j‖^2 at he
    have hqp : 0 < ‖q j‖ := norm_pos_iff.mpr (inv_ne_zero hn)
    have hsq := pow_lt_pow_left₀ (hfar j) hR (by decide : 2 ≠ 0)
    linarith only [he,mul_neg_of_neg_of_pos (sub_neg.mpr hsq) (sq_pos_of_pos hqp)]
  change ∑ j, q j = (m:ℂ)*v at hsum
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hk : k=0
  · subst k
    simp [hmC,v,hne] at hsum
  have hn : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have hs := Finset.sum_lt_sum_of_nonempty hn (fun j _ => hp j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← Complex.re_sum,hsum] at hs
  have he : u*((m:ℂ)*v) = ((m:ℝ):ℂ)*(u*v) := by push_cast; ring
  rw [he,Complex.re_ofReal_mul] at hs
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) (fun j => ‖q j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
  have htri := norm_sum_le (Finset.univ : Finset (Fin k)) q
  rw [hsum,norm_mul,Complex.norm_natCast] at htri
  have hmul := pow_le_pow_left₀ (mul_nonneg hmR.le (norm_nonneg v)) htri 2
  have hcount : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have hc' := mul_le_mul_of_nonneg_right hcount (Finset.sum_nonneg (s:=Finset.univ) fun j _ => sq_nonneg ‖q j‖)
  have hmean : (m:ℝ)*‖v‖^2 ≤ ∑ j, ‖q j‖^2 := by
    apply (mul_le_mul_iff_right₀ hmR).mp
    nlinarith only [hmul,hc,hc']
  nlinarith only [hs,hcount,mul_le_mul_of_nonneg_left hmean hA,mul_le_mul_of_nonneg_left hv hmR.le]

/-- Fixing one coordinate of a symmetric multiaffine polynomial at a point in
the closed disk transforms its diagonal into this normalized polar derivative.
If the original diagonal avoids zero there, so does the new diagonal. -/
theorem disk_polar_step_nonzero {m : ℕ} (hm : 0 < m) (P : ℂ[X]) (hdeg : P.natDegree ≤ m)
    {R : ℝ} (hP : ∀ u : ℂ, ‖u‖ ≤ R → P.eval u ≠ 0)
    {u w : ℂ} (hu : ‖u‖ ≤ R) (hw : ‖w‖ ≤ R) :
    P.eval u + (w-u)/(m:ℂ)*P.derivative.eval u ≠ 0 := by
  classical
  intro hf
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hval := hP u hu
  have hne : u-w ≠ 0 := by
    rintro he
    rw [sub_eq_zero.mp he] at hf hval
    simp [hval] at hf
  obtain ⟨ξ,hξ⟩ := BorceaVariance.multiset_fin_enumeration P.roots
  have hcount := P.card_roots'.trans hdeg
  have hfar (j) : R < ‖ξ j‖ := by
    by_contra! h
    have hj : ξ j ∈ P.roots := by rw [← hξ]; simp
    exact hP _ h (isRoot_of_mem_roots hj)
  apply external_inverse_mean hcount hm ξ hu hw hfar hne
  have hd := (IsAlgClosed.splits P).eval_derivative_eq_eval_mul_sum hval
  rw [← hξ] at hd
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,one_div] at hd
  rw [hd] at hf
  field_simp [hmC] at hf
  simp only [one_div,mul_zero] at hf
  have hh : P.eval u * ((u-w)*(∑ j, (u-ξ j)⁻¹) - (m:ℂ))=0 := by linear_combination -hf
  have hh' := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hval)
  field_simp [hne]
  simp only [one_div]
  linear_combination hh'

private noncomputable def applyCoefficients (L : ℂ[X] →ₗ[ℂ] ℂ) (F : ℂ[X][X]) : ℂ[X] :=
  ofFinsupp (AddMonoidAlgebra.ofCoeff (F.toFinsupp.coeff.mapRange L L.map_zero))

private lemma applyCoefficients_coeff (L : ℂ[X] →ₗ[ℂ] ℂ) (F : ℂ[X][X]) (k : ℕ) :
    (applyCoefficients L F).coeff k = L (F.coeff k) := rfl

private lemma applyCoefficients_degree (L : ℂ[X] →ₗ[ℂ] ℂ) (F : ℂ[X][X]) :
    (applyCoefficients L F).natDegree ≤ F.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [applyCoefficients_coeff,coeff_eq_zero_of_natDegree_lt hk,L.map_zero]

private lemma linear_const (L : ℂ[X] →ₗ[ℂ] ℂ) (b : ℂ) (G : ℂ[X]) :
    L (C b * G)=b*L G := by rw [← smul_eq_C_mul, L.map_smul,smul_eq_mul]

private lemma applyCoefficients_eval (L : ℂ[X] →ₗ[ℂ] ℂ) (F : ℂ[X][X]) (u : ℂ) :
    (applyCoefficients L F).eval u = L (F.eval (C u)) := by
  rw [eval_eq_sum_range' (n:=F.natDegree+1) (by have := applyCoefficients_degree L F; omega),
      eval_eq_sum_range, map_sum L]
  apply Finset.sum_congr rfl
  intro k _
  rw [applyCoefficients_coeff,← map_pow,mul_comm (F.coeff k),linear_const,mul_comm]

private lemma applyCoefficients_derivative (L : ℂ[X] →ₗ[ℂ] ℂ) (F : ℂ[X][X]) :
    (applyCoefficients L F).derivative=applyCoefficients L F.derivative := by
  ext k
  rw [coeff_derivative,applyCoefficients_coeff,applyCoefficients_coeff,coeff_derivative]
  rw [show ((k:ℂ[X])+1)=C ((k:ℂ)+1) by simp,mul_comm (F.coeff (k+1)),linear_const,mul_comm]

/-- Disk coincidence for a scalar linear functional of a product of affine
polynomials. All the variables can be replaced by one variable in the same
closed disk while keeping the functional's exact value. -/
theorem disk_product_coincidence (A B : ℂ[X]) (L : ℂ[X] →ₗ[ℂ] ℂ) {m : ℕ}
    (v : Fin m → ℂ) {R : ℝ} (hR : 0 ≤ R) (hv : ∀ j, ‖v j‖ ≤ R) :
    ∃ u : ℂ, ‖u‖ ≤ R ∧ L ((A+B*C u)^m) = L (∏ j, (A+B*C (v j))) := by
  classical
  induction m generalizing L with
  | zero => exact ⟨0,by simp [hR],by simp⟩
  | succ m ih =>
    let D : ℂ[X][X] := C A + C B * X
    let P := applyCoefficients L (D^(m+1))
    let g (u : ℂ) := A+B*C u
    have hP (u : ℂ) : P.eval u = L ((g u)^(m+1)) := by
      simp [P,applyCoefficients_eval,D,g]
    have hd (u : ℂ) : P.derivative.eval u = ((m:ℂ)+1)*L (g u^m*B) := by
      rw [show P = _ from rfl,applyCoefficients_derivative,applyCoefficients_eval,derivative_pow_succ]
      simp only [D,eval_mul,eval_C,eval_pow,eval_add,eval_X,derivative_add,derivative_C,
        derivative_C_mul_X,zero_add]
      change L (((m:ℂ[X])+1)*g u^m*B) = _
      rw [mul_assoc,show ((m:ℂ[X])+1)=C ((m:ℂ)+1) by simp,linear_const]
    have hdeg : P.natDegree ≤ m+1 := by
      apply (applyCoefficients_degree L _).trans
      have base : D.natDegree ≤ 1 := by
        apply (natDegree_add_le _ _).trans
        simp only [natDegree_C,zero_le, max_eq_right]
        exact (natDegree_mul_le).trans (by simp)
      exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m+1) base)
    let y := L (∏ j, g (v j))
    change ∃ u : ℂ, ‖u‖ ≤ R ∧ L (g u^(m+1)) = y
    by_contra! h
    have hz : ∀ u : ℂ, ‖u‖ ≤ R → (P-C y).eval u ≠ 0 := by
      intro u hu
      simpa only [eval_sub,eval_C,hP,sub_ne_zero] using h u hu
    let L' := L.comp (Algebra.lmul ℂ ℂ[X] (g (v 0)))
    obtain ⟨u,hu,huv⟩ := ih L' (fun j => v j.succ) (fun j => hv j.succ)
    have hy : L (g (v 0)*(g u)^m)=y := by
      change L (g (v 0)*(g u)^m)=L (g (v 0)*∏ j : Fin m, g (v j.succ)) at huv
      simpa only [y,Fin.prod_univ_succ] using huv
    have hdeg' : (P-C y).natDegree ≤ m+1 := (natDegree_sub_le _ _).trans (by simpa using hdeg)
    have hstep := disk_polar_step_nonzero (by omega : 0 < m+1) (P-C y) hdeg' hz hu (hv 0)
    simp only [eval_sub,eval_C,hP,derivative_sub,derivative_C,sub_zero,hd,Nat.cast_add,Nat.cast_one] at hstep
    have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hid : g (v 0)*(g u)^m = (g u)^(m+1)+C (v 0-u)*((g u)^m*B) := by
      dsimp [g]
      rw [map_sub,pow_succ]
      ring
    rw [hid,L.map_add,linear_const] at hy
    apply hstep
    rw [← mul_assoc,div_mul_cancel₀ _ hn]
    linear_combination hy

private noncomputable def segmentFunctional (W : ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun P := ∫ t : ℝ in 0..1, W.eval (t:ℂ)*P.eval (t:ℂ)
  map_add' P Q := by
    simp_rw [eval_add,mul_add]
    rw [intervalIntegral.integral_add]
    · exact ((W.continuous.mul P.continuous).comp Complex.continuous_ofReal).intervalIntegrable _ _
    · exact ((W.continuous.mul Q.continuous).comp Complex.continuous_ofReal).intervalIntegrable _ _
  map_smul' c P := by
    simp only [RingHom.id_apply,smul_eq_C_mul,eval_mul,eval_C,smul_eq_mul]
    simp_rw [mul_left_comm (W.eval _) c]
    rw [intervalIntegral.integral_const_mul]

/-- The beta bridge can collapse its large reciprocal variables to one
complex number in the same closed disk, keeping all small factors in W. -/
theorem disk_integral_product_coincidence (W : ℂ[X]) {m : ℕ} (v : Fin m → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hv : ∀ j, ‖v j‖ ≤ R) :
    ∃ u : ℂ, ‖u‖ ≤ R ∧
      (∫ t : ℝ in 0..1, W.eval (t:ℂ)*(1-(t:ℂ)*u)^m) =
      ∫ t : ℝ in 0..1, W.eval (t:ℂ)*(∏ j, (1-(t:ℂ)*v j)) := by
  obtain ⟨u,hu,hh⟩ := disk_product_coincidence 1 (-X) (segmentFunctional W) v hR hv
  refine ⟨u,hu,?_⟩
  simpa only [segmentFunctional,LinearMap.coe_mk,AddHom.coe_mk,eval_pow,eval_add,eval_sub,eval_neg,
    eval_one,eval_mul,eval_X,eval_C,eval_prod,neg_mul,← sub_eq_add_neg] using hh

end Borcea
