import Borcea.EndpointInnerRatioPhysics

namespace Borcea.InnerRatioGrid
open BorceaVariance MeasureTheory Set

theorem direct_floor_3000 {m : ℕ} (hm : 3000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {K : ℝ} (hCore : let q := reciprocalFamily a ζ
      ‖(a:ℂ)*mean q*jointProduct (fun j=>z (i.succAbove j)) q‖≤K) :
    969/1000-K ≤ a^2*(∫t in (0:ℝ)..1,t*directMajorant (reciprocalFamily a ζ) a t) := by
  let q := reciprocalFamily a ζ
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  have hm0 : 0<m := by omega
  have hn : (3000:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 3000≤m+1 by omega)
  have hD : 1 ≤ D := by
    apply Finset.one_le_prod; intro j _
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hroot : 54 ≤ Real.sqrt ((m:ℝ)+1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hn])
  have hB := v.median_derivative_product_cap (by omega) ζ hζ
  change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) ≤ 33/20 at hB
  have hP : ‖originProduct q a 1‖ ≤ 31/1000 := by
    nlinarith only [hB,mul_le_mul_of_nonneg_left (mul_le_mul hroot hD zero_le_one
      (Real.sqrt_nonneg _)) (norm_nonneg (originProduct q a 1))]
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    hCore
  have hK := (norm_nonneg _).trans hCore
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1, originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1, originProduct q a t))
  linarith only [h,h₂,hP,hJ,mul_le_mul_of_nonneg_right hrat hK,originRemainder_norm_le_direct_integral q a]


end Borcea.InnerRatioGrid
