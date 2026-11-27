import Borcea.EndpointTenthSignedPrimitive
import Borcea.EndpointAngularTruncation

namespace Borcea
open BorceaVariance MeasureTheory

private theorem tenth_direct_at_time {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖ ≤ 1)
    {a t : ℝ} (ha : 0≤a) (ha1 : a≤1/10) (ht : 0≤t) (ht1 : t≤1) :
    directMajorant q a t ≤ (m:ℝ)/(1-a*t)*‖originProduct q a t‖ := by
  let F (j : Fin m) := (1:ℂ)-(a:ℂ)*(t:ℂ)*q j
  have hh j : (1-a*t:ℝ) ≤ ‖F j‖ := by
    have htr := norm_sub_le ((1:ℂ)-(a:ℂ)*(t:ℂ)*q j) (-(a:ℂ)*(t:ℂ)*q j)
    rw [show (1:ℂ)-(a:ℂ)*(t:ℂ)*q j-(-(a:ℂ)*(t:ℂ)*q j)=1 by ring,norm_one] at htr
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ha,Real.norm_of_nonneg ht] at htr
    change 1-a*t≤‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖
    nlinarith only [htr,mul_le_of_le_one_right (mul_nonneg ha ht) (hq j)]
  have prod j : (∏ k ∈ Finset.univ.erase j, ‖F k‖) ≤ ‖originProduct q a t‖/(1-a*t) := by
    rw [le_div_iff₀ (by linarith only [ha1,mul_le_of_le_one_right ha ht1] : 0<1-a*t),originProduct,QuadraticTangZhang.originProduct,norm_prod]
    change _ ≤ ∏ k, ‖F k‖
    rw [←Finset.mul_prod_erase Finset.univ (fun k => ‖F k‖) (Finset.mem_univ j)]
    nlinarith only [mul_le_mul_of_nonneg_left (hh j) (Finset.prod_nonneg (s:=Finset.univ.erase j)
      (fun k _ => norm_nonneg (F k)))]
  calc
    _ ≤ ∑ _j : Fin m, ‖originProduct q a t‖/(1-a*t) := by
      apply Finset.sum_le_sum
      intro j _
      have hq2 : ‖q j‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2
      apply (mul_le_of_le_one_left (Finset.prod_nonneg (s:=Finset.univ.erase j)
        (fun k _ => norm_nonneg (F k))) hq2).trans (prod j)
    _ = _ := by simp; ring


noncomputable def tenthOmittedWeight (a t : ℝ) : ℝ := t/max (9/10) (1-a*t)

theorem EndpointViolation.tenth_signed_fraction {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {H : ℝ} (hH0 : 0≤H) (hH1 : H≤1) :
    let P := rootPoly z
    let q := reciprocalFamily a ζ
    let x : ℂ := ((a*(1-H):ℝ):ℂ)
    1≤‖P.derivative.eval x-(m:ℂ)*mean q*P.eval x‖/((m:ℝ)+1)+
      (m:ℝ)*a^2*(∫ t in (0:ℝ)..H, tenthOmittedWeight a t*‖originProduct q a t‖) := by
  let q := reciprocalFamily a ζ
  let h := a*H
  let f (t : ℝ) := ‖originProduct q a t‖
  let W (t : ℝ) := f t/max (9/10) (1-a*t)
  have ha0 := v.radius_pos.le
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  have hW : Continuous W := by
    apply hf.div (by fun_prop)
    intro u
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<9/10) (le_max_left _ _)).ne'
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hd := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hd.le)
  have hraw := v.shifted_primitive_signed (by omega : 0<m) ζ hζ h
  have hD (t : ℝ) : directMajorant q h t=directMajorant q a (H*t) := by
    simp only [directMajorant,h,Complex.ofReal_mul,mul_assoc]
  have hc : Continuous (fun t : ℝ=>t*directMajorant q h t) := by dsimp [directMajorant]; fun_prop
  have hd : Continuous (fun t : ℝ=>(m:ℝ)*(t*W (H*t))) :=
    continuous_const.mul (continuous_id.mul (hW.comp (continuous_const.mul continuous_id)))
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (by norm_num) (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) (fun t ht=>by
      rw [hD]
      have h0 := mul_nonneg hH0 ht.1
      have h1 := mul_le_one₀ hH1 ht.1 ht.2
      have hu := tenth_direct_at_time q hq ha0 ha h0 h1
      have hd' : 9/10≤1-a*(H*t) := by linarith only [ha,mul_le_of_le_one_right ha0 h1]
      dsimp only [W]
      rw [max_eq_right hd']
      change _ ≤ (m:ℝ)*(t*(‖originProduct q a (H*t)‖/(1-a*(H*t))))
      calc _ ≤ t*((m:ℝ)/(1-a*(H*t))*‖originProduct q a (H*t)‖) := mul_le_mul_of_nonneg_left hu ht.1
           _ = _ := by ring)
  rw [intervalIntegral.integral_const_mul] at hi
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) (fun t : ℝ=>t*W t) H
  simp only [smul_eq_mul,mul_one,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at hs
  have hrem := mul_le_mul_of_nonneg_left hi (sq_nonneg h)
  have hres : h^2*(∫ t in (0:ℝ)..1,t*directMajorant q h t) ≤
      (m:ℝ)*a^2*(∫ t in (0:ℝ)..H,tenthOmittedWeight a t*f t) := by
    apply hrem.trans_eq
    have hfI : (fun t : ℝ=>tenthOmittedWeight a t*f t)=(fun t=>t*W t) := by
      funext t; dsimp only [tenthOmittedWeight,W]; ring
    rw [hfI,←hs]; dsimp only [h]; ring
  dsimp only
  dsimp only at hraw
  rw [show a-h=a*(1-H) by dsimp only [h]; ring] at hraw
  exact hraw.trans (add_le_add le_rfl hres)

end Borcea


