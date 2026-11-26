import Borcea.CenteredMoment
import Borcea.LargeDegree
import BorceaVariance.ReciprocalMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A direct ordinary-root logarithmic test for small nonnegative marks. -/

namespace Borcea.FiniteExclusions

private theorem log_one_sub_lower {a : ℝ} (ha : 0 ≤ a) (hhalf : a ≤ 1/2) :
    -a-a^2 ≤ Real.log (1-a) := by
  let f := fun t : ℝ => Real.log (1-t)+t+t^2
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
      HasDerivAt f ((1-t)⁻¹*(-1)+1+2*t) t := by
    have hne : 1-t ≠ 0 := by linarith [ht.2]
    convert (((Real.hasDerivAt_log hne).comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).add
      (hasDerivAt_id t)).add (hasDerivAt_pow 2 t) using 1 <;> first | rfl | (dsimp [f,Function.comp_def]; ring)
  have hmon : MonotoneOn f (Set.Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hmem := interior_subset ht
    rw [(hd t hmem).deriv]
    have den : 0 < 1-t := by linarith [hmem.2]
    apply (mul_nonneg_iff_of_pos_left den).mp
    field_simp [den.ne']
    nlinarith [mul_nonneg hmem.1 (show 0 ≤ 1-2*t by linarith [hmem.2])]
  have h := hmon (show 0 ∈ Set.Icc (0:ℝ) (1/2) by norm_num) ⟨ha,hhalf⟩ ha
  dsimp [f] at h
  norm_num at h
  linarith

/-- The contribution of one ordinary root to the logarithm of the marked
derivative. The real-part term cancels on summing over centered roots. -/
theorem small_mark_log {a : ℝ} (ha : 0 ≤ a) (hhalf : a ≤ 1/2) (z : ℂ)
    (hne : (a:ℂ)-z ≠ 0) :
    Real.log ‖(a:ℂ)-z‖ ≤ ‖z‖-1-a*z.re+2*a^2 := by
  let x := ‖z‖
  let y := ‖(a:ℂ)-z‖
  have hy : 0 < y := norm_pos_iff.mpr hne
  have hn : ‖(a:ℂ)‖ = a := by simp [Real.norm_of_nonneg ha]
  have xy : y-a ≤ x := by
    have h := norm_sub_le (a:ℂ) z
    rw [hn] at h
    dsimp [x,y]; linarith
  have yx : x ≤ y+a := by
    have h := norm_sub_norm_le z (a:ℂ)
    rw [hn,norm_sub_rev] at h
    dsimp [x,y]; linarith
  have id : y^2 = x^2-2*a*z.re+a^2 := by
    dsimp [x,y]
    rw [norm_sub_rev,BorceaVariance.norm_sub_real_sq]
  have hp : 0 < 1+a := by linarith
  have hm : 0 < 1-a := by linarith
  have hl : Real.log y ≤ (1+a)*y-1-Real.log (1+a) := by
    have h := Real.log_le_sub_one_of_pos (mul_pos hp hy)
    rw [Real.log_mul hp.ne' hy.ne'] at h
    linarith
  have hu : Real.log y ≤ (1-a)*y-1-Real.log (1-a) := by
    have h := Real.log_le_sub_one_of_pos (mul_pos hm hy)
    rw [Real.log_mul hm.ne' hy.ne'] at h
    linarith
  have lh : a-a^2 ≤ Real.log (1+a) := by
    have h := Real.one_sub_inv_le_log_of_pos hp
    have hx : (1+a)⁻¹ ≤ 1-a+a^2 := (inv_le_iff_one_le_mul₀ hp).mpr
      (by nlinarith [pow_nonneg ha 3])
    linarith
  have uh := log_one_sub_lower ha hhalf
  change Real.log y ≤ x-1-a*z.re+2*a^2
  by_cases hc : x ≤ 2-(y-a)
  · nlinarith [mul_nonneg (sub_nonneg.mpr xy) (show 0 ≤ 2-(y-a)-x by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr yx) (show 0 ≤ x+(y+a)-2 by linarith)]

theorem centered_firstMoment_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hc : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n) : (∑ j, ‖z j‖) ≤ n := by
  have ht := MomentCertificate.sharpCenteredMoment_budget z c hz hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin n => (n:ℝ)⁻¹) (fun j => ‖z j‖) (by intros; positivity)
    (by simp [nsmul_eq_mul,hn'.ne']) (by intros; exact norm_nonneg _) (by norm_num : (1:ℝ) ≤ 19/13)
  simp only [← div_eq_inv_mul, ← Finset.sum_div] at h
  have h' := h.trans ((div_le_one hn').mpr ht)
  by_contra! hbad
  exact (not_lt_of_ge h') (Real.one_lt_rpow ((one_lt_div hn').mpr hbad) (by norm_num))

/-- A necessary lower bound on the marked radius of any normalized
counterexample, independent of all critical reciprocal coordinates. -/
theorem small_mark_necessary {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (a : ℝ) (ha : 0 ≤ a) (hhalf : a ≤ 1/2) (hi : z i = (a:ℂ)) (c : ℂ)
    (hc : ∑ j, z j = 0) (hcost : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ n)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    Real.log n ≤ 1-a+(2*(n:ℝ)-1)*a^2 := by
  classical
  let D := Finset.univ.erase i
  have hcard : D.card=n-1 := by simp [D]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmark := norm_derivative_eq_critical_product z (z i)
  have crit : 1 ≤ ((rootPoly z).derivative.roots.map (dist (z i))).prod := by
    apply Multiset.one_le_prod
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hv
    exact hf w (Polynomial.isRoot_of_mem_roots hw)
  have hprod : (n:ℝ) ≤ ∏ j ∈ D, ‖(a:ℂ)-z j‖ := by
    calc
      _ ≤ ‖(rootPoly z).derivative.eval (z i)‖ := by
        rw [hmark]
        exact le_mul_of_one_le_right hn'.le crit
      _ = _ := by rw [derivative_eval_mark,norm_prod,hi]
  have allne (j : Fin n) (hj : j ∈ D) : (a:ℂ)-z j ≠ 0 := by
    intro h
    have hh := Finset.prod_eq_zero hj (f := fun j => ‖(a:ℂ)-z j‖) (by simp [h])
    linarith
  have hlog := Real.log_le_log hn' hprod
  rw [Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (allne j hj))] at hlog
  have hsum := hlog.trans (Finset.sum_le_sum (fun j hj => small_mark_log ha hhalf (z j) (allne j hj)))
  have hr := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  change (∑ j ∈ D, ‖z j‖) + ‖z i‖ = _ at hr
  rw [hi,Complex.norm_real,Real.norm_of_nonneg ha] at hr
  have hreal := Finset.sum_erase_add Finset.univ (fun j => (z j).re) (Finset.mem_univ i)
  change (∑ j ∈ D, (z j).re) + (z i).re = _ at hreal
  have hzero : (∑ j, (z j).re) = 0 := by rw [← Complex.re_sum,hc,Complex.zero_re]
  rw [hzero,hi,Complex.ofReal_re] at hreal
  have hab : (∑ j ∈ D, (z j).re) = -a := by linarith
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hab] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,mul_one] at hsum
  linarith [centered_firstMoment_le (by omega) z c hc hcost]

/-- The degree-148 inner register has no feasible mark of radius at most 1/10. -/
theorem small_mark_148 (z : Fin 148 → ℂ) (i : Fin 148) (a : ℝ) (ha : 0 ≤ a)
    (hi : z i = (a:ℂ)) (c : ℂ) (hc : ∑ j, z j = 0) (hcost : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ 148)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) : 1/10 < a := by
  by_contra! h
  have need := small_mark_necessary (by decide : 2 ≤ 148) z i a ha (by linarith) hi c hc hcost hf
  have hex : Real.exp 4 < 148 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide : (4:ℕ) ≠ 0)).trans (by norm_num)
  have hlog : 4 < Real.log 148 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hex
  norm_num only [Nat.cast_ofNat] at need
  nlinarith [pow_le_pow_left₀ ha h 2]

end Borcea.FiniteExclusions
