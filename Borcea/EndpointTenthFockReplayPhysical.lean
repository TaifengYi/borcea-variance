import Borcea.EndpointTenthFockReplay
import Borcea.EndpointTenthFockProduct
import Borcea.EndpointTenthAngularImaginaryDrift
import Borcea.EndpointSmallDrift300
import Borcea.EndpointTenthCubic
import Borcea.EndpointTenthSignedFraction

namespace Borcea
open BorceaVariance Set MeasureTheory Polynomial

/-- The normalized marked configuration gives a scalar ordinary Fock replay
at its actual mass and imaginary reciprocal energy. -/
theorem EndpointViolation.tenth_fock_replay {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 9/40≤(∑j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) :
    Nonempty (TenthFockReplay ((m:ℝ)*a^2) ((∑j,(reciprocalFamily a ζ j).im^2)/(m:ℝ))) := by
  let mass := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  let μ := mean q
  let I := (∑j,(q j).im^2)/(m:ℝ)
  let ρ := μ.re/a
  let b := |μ.im|/a
  let P := rootPoly z
  let γ := μ/(a:ℂ)
  let f (t : ℝ) := ‖originProduct q a t‖
  let signed (t:ℝ) := ‖P.derivative.eval ((a*(1-t):ℝ):ℂ)-
    (m:ℂ)*μ*P.eval ((a*(1-t):ℝ):ℂ)‖/((m:ℝ)+1)
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hap := v.radius_pos
  have hmpos : 0≤mass := by dsimp only [mass]; positivity
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using h.le)
  have hJ : (∑j,(q j).im^2)=(m:ℝ)*I := by dsimp only [I]; field_simp
  have hM : (∑ j,(q j).re)=(m:ℝ)*a*ρ := by
    rw [←Complex.re_sum,sum_eq_card_mul_mean hm0]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    dsimp only [ρ,μ]; field_simp
  obtain ⟨_,_,_,_,hr,_,hb,_,hW,_⟩ := v.tenth_fock_parameters hm ha ζ hζ
  change I/(22/10)≤ρ at hr
  change 0≤b at hb
  have hρ : ρ≤69/100 := by
    have hh := v.small_drift_lt_from300 hm (by linarith) ζ hζ
    have hs := secondMoment_reciprocal_lt_one hm0 a ζ (fun j=>by
      have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
      simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
    apply (div_le_iff₀ hap).mpr
    dsimp only [μ,q]
    nlinarith only [hh,mul_le_of_le_one_right (by positivity : 0≤69/100*a) hs.le]
  have hγ : (a:ℂ)*γ=μ := by
    dsimp only [γ]
    field_simp [Complex.ofReal_ne_zero.mpr hap.ne']
  refine ⟨{ ρ:=ρ, b:=b, f:=f, signed:=signed, weight:=tenthOmittedWeight a,
            real_lower:=by linarith only [hr], real_upper:=hρ, imag_nonneg:=hb,
            imag_upper:=v.tenth_angular_imaginary_drift_le hm ha ζ hζ,
            continuous_f:=by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop,
            nonneg_f:=fun _=>norm_nonneg _, continuous_weight:=?_, nonneg_weight:=?_,
            weight_bound:=?_,chord:=?_,cubic:=?_,
            ordinary_fock:=fun _ ht _ hk hk1=>v.tenth_fock_product_bound (by omega) ha ζ hζ ht.1 ht.2 hk hk1,
            signed_fock:=?_, primitive:=fun _ ht=>v.tenth_signed_fraction (by omega) ha ζ hζ ht.1 ht.2 }⟩
  · unfold tenthOmittedWeight
    exact continuous_id.div (by fun_prop) (fun t=>
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<9/10) (le_max_left _ _)).ne')
  · intro t ht
    exact div_nonneg ht.1 ((by norm_num : (0:ℝ)≤9/10).trans (le_max_left _ _))
  · intro t ht
    apply div_le_div_of_nonneg_left ht.1 (by linarith only [ht.2] : 0<1-t/10)
    exact (by nlinarith only [mul_le_mul_of_nonneg_right ha ht.1] : 1-t/10≤1-a*t).trans (le_max_right _ _)
  · intro t ht
    have hend : factorMean q a 1≤1 := by
      simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
        (show (∑j,‖1-(a:ℂ)*reciprocalFamily a ζ j‖)≤m from
          v.segment_factor_budget hm0 ζ hζ hap.le le_rfl)
    have hmean := endpoint_angular_factor_cap hm0 q hq hap.le (K:=22/10) (c:=413/1000)
      (by linarith) (by norm_num) (by norm_num) hend (I:=I)
      (by rw [hJ,mul_comm]) ht.1 ht.2
    have hf := originProduct_endpoint_bound hm0 q (a*t)
      (show factorMean q (a*t) 1 ≤ _ by simpa [factorMean,Complex.ofReal_mul] using hmean)
    have hx := Real.add_one_le_exp (-(413/1000*I*a^2*t*(1-t)))
    have he := hf.trans (pow_le_pow_left₀ ((factorMean_nonneg q a t).trans hmean)
      (show 1-413/1000*I*a^2*t*(1-t)≤Real.exp (-(413/1000*I*a^2*t*(1-t))) by linarith only [hx]) m)
    rw [← Real.exp_nat_mul] at he
    have hfun : originProduct q (a*t) 1=originProduct q a t := by
      simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
    rw [hfun] at he
    apply he.trans_eq
    congr 1
    ring
  · intro t ht
    have hi0 : 0<I := by change 9/40≤I at hI; linarith only [hI]
    have h := tenth_signed_cubic q hq hap.le ha ht.1 ht.2 hi0 hJ hW hM.ge
    have hden : 27/10 ≤ 3*(1-a*t) := by linarith only [mul_le_of_le_one_right hap.le ht.2,ha]
    have hfrac : a*t/(3*(1-a*t))≤t/27 := by
      apply (div_le_div₀ (mul_nonneg (by norm_num : (0:ℝ)≤1/10) ht.1) (mul_le_mul_of_nonneg_right ha ht.1)
        (by norm_num : (0:ℝ)<27/10) hden).trans_eq
      ring
    apply h.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left _ hmpos)))
    nlinarith only [mul_le_mul_of_nonneg_right hfrac (sq_nonneg t)]
  · intro t ht k hk hk1
    have h := v.tenth_fock_scaled (by omega) ha ht.1 ht.2 hk hk1 γ
    dsimp only at h
    rw [mul_assoc (m:ℂ) (a:ℂ) γ,hγ] at h
    have hre : γ.re=ρ := by simp [γ,ρ,Complex.div_re]; field_simp [hap.ne']
    have him : |γ.im|=b := by
      dsimp only [γ,b]
      simp [Complex.div_im,abs_div,abs_of_pos hap]; field_simp [hap.ne']
    have hh : ‖1+(mass:ℂ)*(t:ℂ)*(γ-((1-t:ℝ):ℂ))‖ =
        Real.sqrt ((1+mass*t*(ρ-1+t))^2+(mass*t*b)^2) := by
      rw [Complex.norm_def]
      congr 1
      simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
        Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,zero_mul,sub_zero,add_zero,zero_add,hre]
      have hs : γ.im^2=b^2 := by rw [←him,sq_abs]
      nlinarith only [congrArg (fun y:ℝ=>mass^2*t^2*y) hs]
    change signed t≤Real.exp _*probePick ‖1+(mass:ℂ)*(t:ℂ)*(γ-((1-t:ℝ):ℂ))‖ (t/k)/(100*mass) at h
    rw [hh] at h
    exact h

end Borcea

