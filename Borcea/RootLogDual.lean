import Borcea.SmallMark
import Borcea.TwoRay

/-! Global two-ray certificates for the ordinary logarithmic support in
test 3 of the common-exponent register. Each ray needs a logarithmic
tangent and a power tangent, with no sampling of possible ordinary roots. -/

namespace Borcea.FiniteExclusions
open MomentCertificate

/-- An integer-power witness for a supporting line to x^(19/13). -/
private theorem power_tangent {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    (19/13:ℝ)*h^6*x-(6/13:ℝ)*h^19 ≤ x^(19/13:ℝ) := by
  have hh13 := pow_pos hh 13
  have ht := one_add_mul_self_le_rpow_one_add (s := x/h^13-1)
    (by linarith [div_nonneg hx hh13.le]) (by norm_num : (1:ℝ) ≤ 19/13)
  rw [show 1+(x/h^13-1) = x/h^13 by ring,Real.div_rpow hx hh13.le] at ht
  have he : (h^13)^(19/13:ℝ) = h^19 := by
    rw [← Real.rpow_natCast_mul hh.le]; norm_num
  rw [he,le_div_iff₀ (pow_pos hh 19)] at ht
  calc
    _ = (1 + 19/13 * (x/h^13-1))*h^19 := by field_simp [hh.ne']; ring
    _ ≤ _ := ht

private theorem log_ray {a y c L d h : ℝ} (sg : ℝ) (hsg : sg^2=1)
    (hy : 0 < y) (hL : 0 ≤ L) (hd : 0 < d) (hh : 0 < h)
    (hslope : |c-sg/d| ≤ L*(19/13)*h^6) :
    Real.log y+c*(a-sg*y)-L*|a-sg*y|^(19/13:ℝ) ≤
      Real.log d-1+sg*a/d+(6/13)*L*h^19 := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hd)
  rw [Real.log_div hy.ne' hd.ne'] at hlog
  have hp := mul_le_mul_of_nonneg_left (power_tangent (abs_nonneg (a-sg*y)) hh) hL
  have ht := (le_abs_self ((c-sg/d)*(a-sg*y))).trans_eq (abs_mul _ _)
  have hl := ht.trans (mul_le_mul_of_nonneg_right hslope (abs_nonneg _))
  have he : (c-sg/d)*(a-sg*y) = c*(a-sg*y)-sg*a/d+y/d := by
    field_simp [hd.ne']
    linear_combination y*hsg
  rw [he] at hl
  linarith only [hl,hp,hlog]

/-- Two real-ray witnesses bound every complex ordinary root at a fixed
mark. A and B are the endpoints of the marked-radius interval. -/
theorem root_log_dual {a A B c L dp dn hp hn lp ln C : ℝ}
    (hA : A ≤ a) (hB : a ≤ B) (hL : 0 ≤ L)
    (hdp : 0 < dp) (hdn : 0 < dn) (hhp : 0 < hp) (hhn : 0 < hn)
    (sp : |c-1/dp| ≤ L*(19/13)*hp^6) (sn : |c+1/dn| ≤ L*(19/13)*hn^6)
    (hpl : Real.log dp ≤ lp) (hnl : Real.log dn ≤ ln)
    (hpc : lp-1+B/dp+(6/13)*L*hp^19 ≤ C)
    (hnc : ln-1-A/dn+(6/13)*L*hn^19 ≤ C) (z : ℂ) (hne : (a:ℂ)-z ≠ 0) :
    Real.log ‖(a:ℂ)-z‖+c*z.re-L*‖z‖^(19/13:ℝ) ≤ C := by
  let v := (a:ℂ)-z
  let y := ‖v‖
  let w := positiveRay y v.re
  have hy : 0 < y := norm_pos_iff.mpr hne
  have hp' := log_ray (a := a) 1 (by norm_num) hy hL hdp hhp sp
  have hn' := log_ray (a := a) (c := c) (-1) (by norm_num) hy hL hdn hhn (by
    simpa only [neg_div,sub_neg_eq_add] using sn)
  simp only [one_mul,neg_one_mul,sub_neg_eq_add,neg_div] at hp' hn'
  have hpC := hp'.trans (show _ ≤ C by linarith [div_le_div_of_nonneg_right hB hdp.le])
  have hnC := hn'.trans (show _ ≤ C by linarith [div_le_div_of_nonneg_right hA hdn.le])
  obtain ⟨hw,hw1,hmix⟩ := positiveRay_props (Complex.abs_re_le_norm v)
  change 0 ≤ w at hw
  change w ≤ 1 at hw1
  change w*y-(1-w)*y = v.re at hmix
  have hpow := twoRay_cost v a (by norm_num : (0:ℝ) ≤ 19/13) (by norm_num)
  have hv : v-(a:ℂ) = -z := by dsimp [v]; ring
  rw [hv,norm_neg,abs_sub_comm ‖v‖ a,abs_sub_comm (-‖v‖) a,sub_neg_eq_add] at hpow
  change w*|a-y|^(19/13:ℝ)+(1-w)*|a+y|^(19/13:ℝ) ≤ ‖z‖^(19/13:ℝ) at hpow
  have he : w*(a-y)+(1-w)*(a+y) = z.re := by
    change w*y-(1-w)*y = ((a:ℂ)-z).re at hmix
    rw [Complex.sub_re,Complex.ofReal_re] at hmix
    linarith
  have h := add_le_add (mul_le_mul_of_nonneg_left hpC hw)
    (mul_le_mul_of_nonneg_left hnC (sub_nonneg.mpr hw1))
  change Real.log y+c*z.re-L*‖z‖^(19/13:ℝ) ≤ C
  nlinarith only [mul_le_mul_of_nonneg_left hpow hL, h, congrArg (c*·) he]

/-- Rational upper quantization of log d; applications check a single
integer power comparison using the selected denominator N. -/
theorem log_upper_witness {d v : ℝ} {N : ℕ} (hN : 0 < N) (hd : 0 < d)
    (hv : 0 < 1+v/(N:ℝ)) (h : d ≤ (1+v/(N:ℝ))^N) : Real.log d ≤ v := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_log hd h
  rw [Real.log_pow] at hh
  have hl := Real.log_le_sub_one_of_pos hv
  have hx := mul_le_mul_of_nonneg_left hl hn.le
  have he : (N:ℝ)*(1+v/(N:ℝ)-1) = v := by field_simp; ring
  exact hh.trans (hx.trans_eq he)

/-- Summing an ordinary-root support bound retains the contribution of the
mark and the centered power budget. -/
theorem physical_log_upper {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n) (a : ℝ)
    (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (c₀ : ℂ) (hc : ∑ j, z j = 0)
    (hcost : ∑ j, ‖z j-c₀‖^(33/20:ℝ) ≤ n)
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) {c L C : ℝ} (hL : 0 ≤ L)
    (hw : ∀ w : ℂ, (a:ℂ)-w ≠ 0 → Real.log ‖(a:ℂ)-w‖+c*w.re-L*‖w‖^(19/13:ℝ) ≤ C) :
    Real.log ‖(rootPoly z).derivative.eval (z i)‖ ≤
      (↑(n-1):ℝ)*C+c*a+L*((n:ℝ)-a^(19/13:ℝ)) := by
  classical
  let D := Finset.univ.erase i
  have he : ‖(rootPoly z).derivative.eval (z i)‖ = ∏ j ∈ D, ‖(a:ℂ)-z j‖ := by
    rw [derivative_eval_mark,norm_prod,hi]
  have hprod : 0 < ∏ j ∈ D, ‖(a:ℂ)-z j‖ := he ▸ norm_pos_iff.mpr hd
  have hne (j : Fin n) (hj : j ∈ D) : (a:ℂ)-z j ≠ 0 := by
    intro h
    have hh := Finset.prod_eq_zero hj (f := fun j => ‖(a:ℂ)-z j‖) (by simp [h])
    linarith
  rw [he,Real.log_prod (fun _ hj => norm_ne_zero_iff.mpr (hne _ hj))]
  have ht := sharpCenteredMoment_budget z c₀ hc hcost
  have h₁ := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖^(19/13:ℝ)) (Finset.mem_univ i)
  change (∑ j ∈ D, ‖z j‖^(19/13:ℝ)) + ‖z i‖^(19/13:ℝ) = _ at h₁
  rw [hi,Complex.norm_real, Real.norm_of_nonneg ha] at h₁
  have h₂ := Finset.sum_erase_add Finset.univ (fun j => (z j).re) (Finset.mem_univ i)
  have hzero : (∑ j, (z j).re) = 0 := by rw [← Complex.re_sum,hc,Complex.zero_re]
  change (∑ j ∈ D, (z j).re) + (z i).re = _ at h₂
  rw [hzero,hi,Complex.ofReal_re] at h₂
  have hl := Finset.sum_le_sum (s := D) (fun j hj => hw (z j) (hne j hj))
  have hd' : D.card = n-1 := by simp [D]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,hd'] at hl
  linarith only [hl,congrArg (c*·) h₂,mul_le_mul_of_nonneg_left (h₁.le.trans ht) hL]

/-- Lower logarithmic product estimate, including the reciprocal second
moment of the same critical multiset, for comparison against a dual cap. -/
theorem physical_log_lower {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n) (a : ℝ)
    (hi : z i = (a:ℂ)) (hd : (rootPoly z).derivative.eval (z i) ≠ 0)
    (ζ : Fin (n-1) → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    let s := BorceaVariance.secondMoment (BorceaVariance.reciprocalFamily a ζ)
    Real.log n ≤ Real.log ‖(rootPoly z).derivative.eval (z i)‖ + (↑(n-1):ℝ)/2*(s-1) := by
  let s := BorceaVariance.secondMoment (BorceaVariance.reciprocalFamily a ζ)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hdR := norm_pos_iff.mpr hd
  have h := reciprocal_second_moment_lower hn z (z i)
  rw [← hζ] at h
  have hpow : (((n:ℝ)/‖(rootPoly z).derivative.eval (z i)‖)^2) ≤ s^(n-1) := by
    conv_rhs at h => rw [hi]
    simpa [s,BorceaVariance.secondMoment,QuadraticTangZhang.secondMoment,BorceaVariance.reciprocalFamily,
      Complex.normSq_eq_norm_sq,List.map_ofFn,List.sum_ofFn,Function.comp_def,dist_eq_norm,inv_pow,div_pow] using h
  have hs : 0 < s := by
    have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg _
    by_contra! hh
    rw [show s=0 by linarith,zero_pow (by omega : n-1 ≠ 0)] at hpow
    exact (not_lt_of_ge hpow) (sq_pos_of_pos (div_pos hnR hdR))
  have hlog := Real.log_le_log (sq_pos_of_pos (div_pos hnR hdR)) hpow
  rw [Real.log_pow,Real.log_pow,Real.log_div hnR.ne' hdR.ne'] at hlog
  have hsl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs) (Nat.cast_nonneg (α:=ℝ) (n-1))
  change Real.log n ≤ Real.log ‖(rootPoly z).derivative.eval (z i)‖+(↑(n-1):ℝ)/2*(s-1)
  push_cast at hlog
  linarith

end Borcea.FiniteExclusions
