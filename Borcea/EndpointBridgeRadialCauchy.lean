import Borcea.EndpointTenthRadialFock
import Borcea.EndpointMediumDerivative
import Borcea.EndpointSignedCoreRadius
import Borcea.EndpointBridgeLowDrift300

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

/-- The radial Cauchy bound for the derivative at the ordinary median,
retaining both the dispersion and the critical determinant. -/
theorem EndpointViolation.median_derivative_radial_cap {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {ω : ℝ} (hw : 0≤ω) (hw' : ω≤(∑ j,|‖z j‖-1|)/((m:ℝ)+1)) :
    let D := ∏ j,‖(a:ℂ)-ζ j‖
    ‖originProduct (reciprocalFamily a ζ) a 1‖*(Real.sqrt ((m:ℝ)+1)*D) ≤
      (33/10)*Real.exp (-((m:ℝ)+1)*ω^2/8) := by
  let n := (m:ℝ)+1
  let D := ∏ j,‖(a:ℂ)-ζ j‖
  let B := ‖originProduct (reciprocalFamily a ζ) a 1‖
  have hn : 300≤n := by dsimp [n]; exact_mod_cast (show 300≤m+1 by omega)
  have hnp : 0<n := by linarith
  have hs := Real.sqrt_pos.mpr hnp
  have hs2 := Real.sq_sqrt hnp.le
  have hmin : 10≤Real.sqrt n := (Real.le_sqrt (by norm_num) hnp.le).mpr (by linarith)
  let R := 1/(2*Real.sqrt n)
  have hR : 0<R := by dsimp only [R]; positivity
  have hrad : ‖(0:ℂ)‖+R≤1/10 := by
    simp only [norm_zero,zero_add,R]; rw [div_le_iff₀ (by positivity)]; linarith only [hmin]
  have hg := median_radial_gaussian_derivative (by omega : 0<m+1) z v.total v.median hw
    (by simpa only [Nat.cast_add,Nat.cast_one] using hw') 0 0 1 hR hrad
  simp only [zero_mul,one_mul,zero_add,norm_zero,map_zero,mul_zero,add_zero,norm_one,Nat.cast_add,Nat.cast_one,
    zero_pow (by decide : (2:ℕ)≠0)] at hg
  have hP : probePick 0 (1/R)=2*Real.sqrt n := by
    rw [show 1/R=2*Real.sqrt n by dsimp [R];simp]
    unfold probePick;rw [if_neg (by linarith only [hs])];ring
  rw [hP] at hg
  have hnr : n*R^2=1/4 := by dsimp only [R]; rw [div_pow,mul_pow,hs2];field_simp;norm_num
  have hE : Real.exp (1/2:ℝ)≤33/20 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num)
    rw [←Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
  change ‖(rootPoly z).derivative.eval 0‖ ≤ Real.exp (n*(2*R^2-ω^2/8))*(2*Real.sqrt n) at hg
  rw [show n*(2*R^2-ω^2/8)=1/2+(-n*ω^2/8) by linarith only [hnr],Real.exp_add] at hg
  have hd := norm_derivative_eq_critical_product z (z i)
  rw [←hζ] at hd
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
    v.mark_eq,dist_eq_norm,Nat.cast_add,Nat.cast_one] at hd
  have he := v.derivative_product_at_shift ζ hζ a 1
  rw [mul_one,sub_self,Complex.ofReal_zero] at he
  rw [he,norm_mul,v.mark_eq,hd] at hg
  change (n*D)*B≤Real.exp (1/2)*Real.exp (-n*ω^2/8)*(2*Real.sqrt n) at hg
  change B*(Real.sqrt n*D)≤33/10*Real.exp (-n*ω^2/8)
  apply (mul_le_mul_iff_right₀ hs).mp
  nlinarith only [hg,congrArg (fun x : ℝ => x*(D*B)) hs2,
    mul_le_mul_of_nonneg_right hE (mul_nonneg (Real.exp_pos (-n*ω^2/8)).le hs.le)]

/-- The real signed centroid estimate exposes the tradeoff between small
radial deviation and a large derivative determinant, at arbitrary radii. -/
theorem EndpointViolation.real_drift_radial_defect {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let D := ∏ j,‖(a:ℂ)-ζ j‖
    let ω := (∑ j,|‖z j‖-1|)/((m:ℝ)+1)
    (m:ℝ)*(a-(mean (reciprocalFamily a ζ)).re-ω)≤D-D⁻¹ := by
  let c := (∑ j,z j)/((m:ℂ)+1)
  let q := reciprocalFamily a ζ
  have hfar j : 1≤‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have h := signed_centroid_defect hm z ζ hζ a hfar
  change (m:ℝ)*‖(a:ℂ)-c-conj (mean q)‖≤_ at h
  have hr := Complex.re_le_norm ((a:ℂ)-c-conj (mean q))
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at hr
  have hb := norm_sum_le_radial_deviation z v.median
  have hc : c.re≤(∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
    apply (Complex.re_le_norm c).trans
    dsimp only [c]; rw [norm_div,show ‖(m:ℂ)+1‖=(m:ℝ)+1 by simpa using Complex.norm_natCast (m+1)]
    exact div_le_div_of_nonneg_right hb (by positivity)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [hr,hc]


/-- The centroid bound gives exponential derivative decay at low real
drift. A large critical determinant gives the same estimate directly. -/
theorem EndpointViolation.inner_derivative_log_six {m : ℕ} (hm : 6000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hμ : (mean (reciprocalFamily a ζ)).re≤7/20*a) :
    ‖originProduct (reciprocalFamily a ζ) a 1‖ ≤ Real.exp (-(6:ℝ)) := by
  let q := reciprocalFamily a ζ
  let B := ‖originProduct q a 1‖
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hmR : (6000:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have hD : 1≤D := by
    apply Finset.one_le_prod
    intro j _
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hr : 77≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have hB : 0≤B := norm_nonneg _
  have h410 : Real.exp (6:ℝ)≤410 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith only [Real.exp_one_lt_d9]) 6
    rw [←Real.exp_nat_mul] at h; norm_num at h; linarith only [h]
  rw [Real.exp_neg,←one_div]
  apply le_trans _ (one_div_le_one_div_of_le (Real.exp_pos _) h410)
  change B≤1/410
  by_cases hd : 10≤D
  · have h := v.median_derivative_product_cap (by omega) ζ hζ
    change B*(Real.sqrt ((m:ℝ)+1)*D)≤33/20 at h
    nlinarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul hr hd (by norm_num) (Real.sqrt_nonneg _)) hB]
  · have h := v.real_drift_radial_defect (by omega) ζ hζ
    change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at h
    have hω : 63/1000≤ω := by
      by_contra! bad
      have he : (1/500:ℝ) < a-(mean q).re-ω := by change (mean q).re≤7/20*a at hμ; linarith only [ha,hμ,bad]
      nlinarith only [h,le_of_not_ge hd,inv_nonneg.mpr (by linarith only [hD] : 0≤D),
        mul_le_mul hmR he.le (by norm_num) hmp.le]
    have he := v.median_derivative_radial_cap (by omega) ζ hζ (by norm_num : 0≤(63/1000:ℝ)) hω
    change B*(Real.sqrt ((m:ℝ)+1)*D)≤33/10*Real.exp (-((m:ℝ)+1)*(63/1000)^2/8) at he
    have h18 : (88/5:ℝ)≤Real.exp (297/100) := by
      apply le_trans _ (exp_lower_quadratic_after_nat 2 (by norm_num : (2:ℝ)≤297/100))
      norm_num
    have hne := (Real.exp_le_exp.mpr (show -((m:ℝ)+1)*(63/1000)^2/8 ≤ -(297/100) by linarith only [hmR])).trans
      (show Real.exp (-(297/100:ℝ))≤1/(88/5) by rw [Real.exp_neg,←one_div];exact one_div_le_one_div_of_le (by norm_num) h18)
    nlinarith only [he,hne,mul_le_mul_of_nonneg_left (mul_le_mul hr hD zero_le_one (Real.sqrt_nonneg _)) hB]

end Borcea
