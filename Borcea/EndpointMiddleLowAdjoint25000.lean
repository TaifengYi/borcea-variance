import Borcea.EndpointMiddleCubic25000
import Borcea.EndpointHundredthCompactMoments

namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem adjoint_primitive_price {m : ℕ} {W a R N : ℝ}
    (hm : (5000:ℝ)≤m) (_hw : 0≤W) (hW : W≤m) (ha : 0<a) (hN : 0≤N)
    (hsize : a*N^2≤2*(m:ℝ)*R) (hR : R≤(m:ℝ)/100) :
    (Real.sqrt W+N)/((m:ℝ)+1)*(a*Real.exp (1-a))≤8/25 := by
  have hm0 : 0≤(m:ℝ) := Nat.cast_nonneg _
  have root : Real.sqrt W≤(m:ℝ)/60 := (Real.sqrt_le_left (by positivity)).mpr
    (by nlinarith only [hW,mul_le_mul_of_nonneg_right hm hm0])
  have size : a*N^2≤(m:ℝ)^2/50 := by nlinarith only [hsize,mul_le_mul_of_nonneg_left hR hm0]
  have hn : 0<(m:ℝ)+1 := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ hn]
  rcases le_total (1/2:ℝ) a with h | h
  · have hs : N≤(m:ℝ)/5 := (sq_le_sq₀ hN (by positivity)).mp
        (by nlinarith only [size,mul_le_mul_of_nonneg_right h (sq_nonneg N)])
    have e : a*Real.exp (1-a)≤1 := by
      rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (a-1)]
    nlinarith only [mul_le_mul_of_nonneg_left e (add_nonneg (Real.sqrt_nonneg W) hN),root,hs,hm0]
  · have hs : a*N≤(m:ℝ)/10 := (sq_le_sq₀ (mul_nonneg ha.le hN) (by positivity)).mp (by
        nlinarith only [mul_le_mul_of_nonneg_left size ha.le,mul_le_mul_of_nonneg_right h (sq_nonneg (m:ℝ))])
    have e := (Real.exp_le_exp.mpr (show 1-a≤1 by linarith)).trans Real.exp_one_lt_d9.le
    have hA := mul_le_mul_of_nonneg_left root ha.le
    have hB := mul_le_mul_of_nonneg_right h hm0
    nlinarith only [mul_le_mul_of_nonneg_left e (mul_nonneg ha.le (add_nonneg (Real.sqrt_nonneg W) hN)),hs,hA,hB,hm0]

/-- The exact Gaussian adjoint excludes the lower positive-drift band on
the full compact annulus from degree 5001 given a cubic error budget. -/
theorem EndpointViolation.compact_low_positive_adjoint_of_cubic {m : ℕ} (hm : 5000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (intBound : (∫u in (0:ℝ)..a,u^2*directMajorant (reciprocalFamily a ζ) u 1) ≤ 11/100)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let Q := ∑j,q j^2
  let V := Real.sqrt W+‖M‖
  let K := markedGaussianAdjoint M Q
  let F (u : ℝ) := originProduct q 1 u
  let G (u : ℝ) := (u:ℂ)^2*adjointCubic q u*K u
  let D (u : ℝ) := u^2*directMajorant q u 1
  have hm0 : 0<m := by omega
  have hmR : (5000:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hp := v.radius_pos
  obtain ⟨hJ,_,hmW,has⟩ := v.hundredth_compact_moments hm0 ha ha6 ζ hζ hhi
  change (m:ℝ)≤17/2*W at hmW
  obtain ⟨hWm,_,hR,_,hC,hQ,hN⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hWm
  change 0≤M.re at hR
  change Q.re=W-2*(∑j,(q j).im^2) at hC
  change ‖Q‖≤W at hQ
  change a*‖M‖^2≤2*(m:ℝ)*M.re at hN
  have hW : 0<W := by linarith only [hmW,hmp]
  have hV : 0<V := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hW) (norm_nonneg _)
  have hμ : (mean q).re=M.re/(m:ℝ) := by
    change (∑j,(q j).re)/(m:ℝ)=M.re/(m:ℝ)
    rw [Complex.re_sum]
  change 1/300≤(mean q).re at hlo
  change (mean q).re≤1/100 at hhi
  rw [hμ] at hlo hhi
  have hRU : M.re≤(m:ℝ)/100 := by linarith only [(div_le_iff₀ hmp).mp hhi]
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have H := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using H.le)
  change (∑j,(q j).im^2)≤23/100*W at hJ
  have hQC : 54/100*W≤Q.re := by linarith only [hJ,hC]
  have sector := markedGaussianAdjoint_sector M Q hW hR hQC hQ
  have adj (t : ℝ) (ht : 0≤t) : V*‖K t‖≤23/5 := markedGaussianAdjoint_weight M Q hW hR hQC hQ ht
  have hK : Continuous K := continuous_iff_continuousAt.mpr fun t => (markedGaussianAdjoint_deriv M Q t).continuousAt
  have hF : ∀ u : ℝ, F u = ∏ j,(1-(u:ℂ)*q j) := by intro u; simp [F,originProduct,QuadraticTangZhang.originProduct]
  have hEnd : ‖F a‖≤1/1000 := by
    have e := reciprocal_segment_decay q hq hp.le (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
    rw [←Complex.re_sum] at e
    change ‖∏ j,(1-(a:ℂ)*q j)‖≤Real.exp (-(a^2*W-2*a*M.re)/(2*(1+a))) at e
    have hWs : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
    change 997/10000≤a*secondMoment q at has
    change 6*(mean q).re≤a*secondMoment q at hscale
    rw [hμ] at hscale
    have scale : 6*M.re≤a*W := by
      rw [hWs]; have H := mul_le_mul_of_nonneg_right hscale hmp.le
      rw [mul_assoc 6,div_mul_cancel₀ _ hmp.ne'] at H
      linarith only [H]
    have mass : (4985/10)*a≤a^2*W := by
      rw [hWs]
      have hh := mul_le_mul hmR has (by norm_num) hmp.le
      nlinarith only [mul_le_mul_of_nonneg_left hh hp.le]
    have e7 := exp_lower_quadratic_after_nat (x:=7) 7 (by norm_num)
    rw [hF]
    apply e.trans ((Real.exp_le_exp.mpr (by
      rw [div_le_iff₀ (by positivity : 0<2*(1+a))]
      nlinarith only [mass,ha,mul_le_mul_of_nonneg_left scale hp.le] :
      -(a^2*W-2*a*M.re)/(2*(1+a)) ≤ -(7:ℝ))).trans ?_)
    rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num); norm_num at e7; linarith
  have boundary : V*‖F a*K a‖≤23/5000 := by
    rw [norm_mul]
    nlinarith only [mul_le_mul hEnd (adj a hp.le) (mul_nonneg hV.le (norm_nonneg _)) (by norm_num)]
  have phys := v.middle_full_primitive_radius hm0 ζ hζ
  change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a) at phys
  simp_rw [←hF] at phys
  have price := adjoint_primitive_price hmR hW.le hWm hp (norm_nonneg M) hN hRU
  have prim : V*‖∫u in (0:ℝ)..a,F u‖≤8/25 := by
    have u := (le_div_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr (by linarith only [phys] :
      ‖∫u in (0:ℝ)..a,F u‖*((m:ℝ)+1)≤a*Real.exp (1-a))
    exact (mul_le_mul_of_nonneg_left u hV.le).trans ((by ring : V*(a*Real.exp (1-a)/((m:ℝ)+1)) =
      V/((m:ℝ)+1)*(a*Real.exp (1-a))) ▸ price)
  have integral := intBound
  have hG : Continuous G := by dsimp [G,adjointCubic]; fun_prop
  have hD : Continuous D := by dsimp [D,directMajorant]; fun_prop
  have cubic : V*‖∫u in (0:ℝ)..a,G u‖≤23/5*(11/100) := by
    have base := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=G) hp.le
    apply (mul_le_mul_of_nonneg_left base hV.le).trans
    rw [←intervalIntegral.integral_const_mul]
    apply (intervalIntegral.integral_mono_on (μ:=volume) (f:=fun u=>V*‖G u‖) (g:=fun u=>(23/5:ℝ)*D u) hp.le ((continuous_const.mul hG.norm).intervalIntegrable _ _)
      ((continuous_const.mul hD).intervalIntegrable _ _) ?_).trans
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left integral (by norm_num)
    · intro u hu
      have ab := adjointCubic_scaled_bound q hq (a:=1) (by norm_num) u
      simp only [Complex.ofReal_one,one_mul,one_pow] at ab
      have swap : directMajorant q 1 u=directMajorant q u 1 := by simp [directMajorant]
      rw [swap] at ab
      have pos : 0≤directMajorant q u 1 := by unfold directMajorant; positivity
      dsimp only [G,D]; rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.1]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul ab (adj u hu.1)
        (mul_nonneg hV.le (norm_nonneg _)) pos) (sq_nonneg u)]
  have idt := marked_adjoint_identity q a K (fun _=>0) continuous_const (fun t=>by
    simpa [M,Q] using markedGaussianAdjoint_deriv M Q t)
  simp only [mul_zero,intervalIntegral.integral_zero,sub_zero] at idt
  change K 0=F a*K a+(∫u in (0:ℝ)..a,F u)+(∫u in (0:ℝ)..a,G u) at idt
  have tri := (norm_add_le (F a*K a+∫u in (0:ℝ)..a,F u) (∫u in (0:ℝ)..a,G u)).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [←idt] at tri
  change 85/100≤V*‖K 0‖ at sector
  linarith only [sector,mul_le_mul_of_nonneg_left tri hV.le,boundary,prim,cubic]

/-- The checked cubic integral gives unconditional exclusion at degree 25001. -/
theorem EndpointViolation.compact_low_positive_adjoint_25000 {m : ℕ} (hm : 25000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  obtain ⟨hJ,_,hmW⟩ := v.compact_hundredth_moments hm0 ha ha6 ζ hζ hhi
  have hw := (v.gaussian_reciprocal_moments hm0 ζ hζ).1
  have hμ : (mean q).re=R/(m:ℝ) := rfl
  have hh := v.cubic_adjoint_integral_25000 hm ζ hζ ha6 (by
    refine ⟨hmW,hw,?_,?_,hJ⟩
    · change 1/300≤(mean q).re at hlo
      rw [hμ] at hlo
      linarith only [(le_div_iff₀ hmp).mp hlo]
    · change (mean q).re≤1/100 at hhi
      rw [hμ] at hhi
      linarith only [(div_le_iff₀ hmp).mp hhi])
  exact v.compact_low_positive_adjoint_of_cubic (by omega) ζ hζ ha ha6 hlo hhi (hh.trans (by norm_num)) hscale

end Borcea
