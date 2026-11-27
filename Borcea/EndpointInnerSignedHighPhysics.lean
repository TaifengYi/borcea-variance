import Borcea.EndpointInnerSignedEnvelope
import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointSharpDerivativeGain
import Borcea.EndpointSignedCoreDriftGap
import Borcea.EndpointHighDriftShape

namespace Borcea.InnerSignedAnnulus.High
open BorceaVariance MeasureTheory Set InnerRatioGrid FiniteCells

theorem physical_product {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {r Y : ℝ} (ha1 : a<1) (hr : 0<r)
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hY : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    let q := reciprocalFamily a ζ
    0≤a^2*directMajorant q a t ∧
    a^2*directMajorant q a t ≤ Y/(1-a*t)*Real.exp (-Y*max 0 (phase a (secondMoment q) r t)) := by
  let q := reciprocalFamily a ζ
  let W := (m:ℝ)*secondMoment q
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1;rw [norm_inv];exact inv_le_one_of_one_le₀
      (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have hp := v.radius_pos
  have hW := sum_sq_eq_card_mul_secondMoment hm q
  change ∑j,‖q j‖^2=W at hW
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hs : 0<secondMoment q := by
    obtain ⟨_,lo,_,_,_,_,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
    change (m:ℝ)≤(1+a)^2*(∑j,‖q j‖^2) at lo
    rw [hW] at lo
    have h := pos_of_mul_pos_right (hm'.trans_le lo) (sq_nonneg (1+a))
    exact pos_of_mul_pos_right h hm'.le
  have hw := mul_pos hm' hs
  have hr' : ∑j,(q j).re=a*W*r := by
    change (∑j,(q j).re)/(m:ℝ)=r*a*secondMoment q at hR
    dsimp only [W];nlinarith only [(div_eq_iff hm'.ne').mp hR]
  have hJ := (v.gaussian_reciprocal_moments hm ζ hζ).2.2.2.1
  rw [Complex.re_sum] at hJ
  have hEnd := v.segment_factor_budget hm ζ hζ hp.le le_rfl
  have he := eliminated_product q hq hp ha1 hs hw rfl hW hr hr' hJ hEnd ht ht1
  have hprod : ‖originProduct q a t‖≤Real.exp (-Y*max 0 (phase a (secondMoment q) r t)) := by
    rcases le_total 0 (phase a (secondMoment q) r t) with hh|hh
    · rw [max_eq_right hh,hY];exact he
    · rw [max_eq_left hh,mul_zero,Real.exp_zero]
      exact v.tenth_product_le_one hm ζ hζ ht ht1
  have hat := mul_nonneg hp.le ht
  have hu := (mul_le_of_le_one_right hp.le ht1).trans_lt ha1
  have hd := HighDrift.omitted_from_full hm q hq hat hu
  have hj : directMajorant q (a*t) 1=directMajorant q a t := by simp [directMajorant,Complex.ofReal_mul]
  have hk : originProduct q (a*t) 1=originProduct q a t := by simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
  rw [hj,hk] at hd
  have hd' := mul_le_mul_of_nonneg_left hd (sq_nonneg a)
  have hYw : Y=a^2*W := hY
  have hYp : 0≤Y := hYw ▸ mul_nonneg (sq_nonneg a) hw.le
  have hnorm : 0≤directMajorant q a t := by
    unfold directMajorant
    exact Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _=>norm_nonneg _)
  refine ⟨mul_nonneg (sq_nonneg a) hnorm,?_⟩
  apply hd'.trans
  calc _ = Y/(1-a*t)*‖originProduct q a t‖ := by rw [hYw];dsimp [W];ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hprod (div_nonneg hYp (sub_nonneg.mpr hu.le))

theorem sharp_origin_floor {m : ℕ} (hm : 2000≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {K : ℝ} (hc : ‖(a:ℂ)*mean (reciprocalFamily a ζ)*
      jointProduct (fun j=>z (i.succAbove j)) (reciprocalFamily a ζ)‖≤K) (ha : a<1) :
    let q := reciprocalFamily a ζ
    Real.log ‖originProduct q a 1‖ ≤ -(15/4:ℝ) ∧
    977/1000-K≤a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hm0 : 0<m := by omega
  have hp := v.radius_pos
  have hfar (j) : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hB := v.sharp_derivative_product_cap (by omega) ζ hζ
  change ‖originProduct q a 1‖*Real.sqrt ((m:ℝ)+1)≤(Real.sqrt s)^m at hB
  have hB' := hB.trans (pow_le_one₀ (Real.sqrt_nonneg _) (by
    exact (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1)).mpr (by simpa using hs)))
  have hmR : (2000:ℝ)≤m := by exact_mod_cast hm
  have hroot : 44≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have hP : ‖originProduct q a 1‖*44≤1 :=
    (mul_le_mul_of_nonneg_left hroot (norm_nonneg _)).trans hB'
  have he : Real.exp (15/4:ℝ)≤44 := by
    have h := FockArithmetic.expUp_sound (15/4) (by norm_num)
    have h' : FockArithmetic.expUp (15/4)≤44 := by decide +kernel
    exact (show Real.exp (15/4:ℝ)≤(FockArithmetic.expUp (15/4):ℝ) by simpa using h).trans
      (by exact_mod_cast h')
  have hlog : Real.log ‖originProduct q a 1‖ ≤ -(15/4:ℝ) := by
    have hpos : 0<‖originProduct q a 1‖ := by
      unfold originProduct QuadraticTangZhang.originProduct
      rw [norm_prod];apply Finset.prod_pos;intro j _
      simp only [Complex.ofReal_one,mul_one]
      have L := norm_sub_norm_le (1:ℂ) ((a:ℂ)*q j)
      have hq : ‖q j‖≤1 := by change ‖((a:ℂ)-ζ j)⁻¹‖≤1;rw [norm_inv];exact inv_le_one_of_one_le₀ (hfar j).le
      rw [norm_one,norm_mul,Complex.norm_of_nonneg hp.le] at L
      linarith only [L,mul_le_of_le_one_right hp.le hq,ha]
    rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left he hpos.le).trans hP
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ) hc
  have hK := (norm_nonneg _).trans hc
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t))
  exact ⟨hlog,by linarith only [h,h₂,hP,hJ,mul_le_mul_of_nonneg_right hrat hK,originRemainder_norm_le_direct_integral q a]⟩

end Borcea.InnerSignedAnnulus.High
