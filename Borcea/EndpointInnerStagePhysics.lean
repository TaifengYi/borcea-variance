import Borcea.EndpointInnerSignedHighPhysics
import Borcea.EndpointHalfMarkCore

namespace Borcea.InnerSignedAnnulus.High
open BorceaVariance MeasureTheory Set InnerRatioGrid FiniteCells

theorem stage_origin_floor {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {L B K : ℝ} (hB0 : 0<B) (hroot : B≤Real.sqrt ((m:ℝ)+1)) (he : Real.exp L≤B) (hc : ‖(a:ℂ)*mean (reciprocalFamily a ζ)*
      jointProduct (fun j=>z (i.succAbove j)) (reciprocalFamily a ζ)‖≤K) (ha : a<1) :
    let q := reciprocalFamily a ζ
    Real.log ‖originProduct q a 1‖ ≤ -L ∧
    1-1/B-K≤a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) := by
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
  have hP : ‖originProduct q a 1‖≤1/B := (le_div_iff₀ hB0).mpr
    ((mul_le_mul_of_nonneg_left hroot (norm_nonneg _)).trans hB')
  have hlog : Real.log ‖originProduct q a 1‖ ≤ -L := by
    have hpos : 0<‖originProduct q a 1‖ := by
      unfold originProduct QuadraticTangZhang.originProduct
      rw [norm_prod];apply Finset.prod_pos;intro j _
      simp only [Complex.ofReal_one,mul_one]
      have L := norm_sub_norm_le (1:ℂ) ((a:ℂ)*q j)
      have hq : ‖q j‖≤1 := by change ‖((a:ℂ)-ζ j)⁻¹‖≤1;rw [norm_inv];exact inv_le_one_of_one_le₀ (hfar j).le
      rw [norm_one,norm_mul,Complex.norm_of_nonneg hp.le] at L
      linarith only [L,mul_le_of_le_one_right hp.le hq,ha]
    rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left he hpos.le).trans ((le_div_iff₀ hB0).mp hP)
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ) hc
  have hK := (norm_nonneg _).trans hc
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t))
  exact ⟨hlog,by linarith only [h,h₂,hP,hJ,mul_le_mul_of_nonneg_right hrat hK,originRemainder_norm_le_direct_integral q a]⟩

end Borcea.InnerSignedAnnulus.High


