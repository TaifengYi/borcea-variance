import Borcea.DirectPrimitive
import Borcea.EndpointReduction
import Borcea.Integral

namespace Borcea
open BorceaVariance

/-- The direct primitive inequality truncated at distance h from the mark. -/
theorem EndpointViolation.shifted_primitive_weighted {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {h M : ℝ} (hh : 0 ≤ h)
    (hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ M) :
    let q := reciprocalFamily a ζ
    1 ≤ ‖originProduct q h 1‖ + ‖mean q‖*M + h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) := by
  let q := reciprocalFamily a ζ
  let I := ∫ t in (0:ℝ)..1, originProduct q h t
  have hd : (m:ℝ) ≤ ‖(rootPoly z).derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product]
    have hp : 1 ≤ ((rootPoly z).derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
      exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (m:ℝ)+1 by positivity)]
  have hid := marked_integral_identity z i ((a-h:ℝ):ℂ) v.simple
  have shift : ((a-h:ℝ):ℂ)-z i = -(h:ℂ) := by rw [v.mark_eq]; push_cast; ring
  rw [shift,←hζ] at hid
  have intEq (t : ℝ) : (((List.ofFn ζ : List ℂ) : Multiset ℂ).map
      (fun w => 1+(z i-w)⁻¹*(-(h:ℂ)*(t:ℂ)))).prod = originProduct q h t := by
    simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,
      Function.comp_def,originProduct,QuadraticTangZhang.originProduct,q,reciprocalFamily,v.mark_eq]
    apply Finset.prod_congr rfl
    intro j _
    ring
  simp_rw [intEq] at hid
  have he := congrArg norm hid
  change ‖(-(h:ℂ)*(rootPoly z).derivative.eval (z i))*I‖ = _ at he
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hh] at he
  have hcore : ‖(m:ℂ)*(h:ℂ)*mean q*I‖ ≤ ‖mean q‖*M := by
    have bound : (m:ℝ)*h*‖I‖ ≤ M := by
      have h2 := mul_le_mul_of_nonneg_right hd hh
      nlinarith only [he,hM,mul_le_mul_of_nonneg_right h2 (norm_nonneg I)]
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hh]
    nlinarith only [mul_le_mul_of_nonneg_left bound (norm_nonneg (mean q))]
  have hdif := differential_identity hm q h
  change originProduct q h 1+(m:ℂ)*(h:ℂ)*mean q*I+originRemainder q h=1 at hdif
  have tri := (norm_add_le (originProduct q h 1+(m:ℂ)*(h:ℂ)*mean q*I) (originRemainder q h)).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [hdif,norm_one] at tri
  exact tri.trans (add_le_add (add_le_add (le_refl _) hcore)
    (originRemainder_norm_le_direct_integral q h))

theorem EndpointViolation.shifted_primitive_exact {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {h M : ℝ} (hh : 0 ≤ h)
    (hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ M) :
    let q := reciprocalFamily a ζ
    1 ≤ ‖originProduct q h 1‖ + M + h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) := by
  let q := reciprocalFamily a ζ
  have hf j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hmean := QuadraticTangZhang.norm_meanComplex_le_one hm q (secondMoment_reciprocal_lt_one hm a ζ hf).le
  have he := v.shifted_primitive_weighted hm ζ hζ hh hM
  have hm0 : 0≤M := (norm_nonneg _).trans hM
  have h := mul_le_of_le_one_left hm0 hmean
  exact he.trans (add_le_add (add_le_add le_rfl h) le_rfl)

/-- The direct primitive inequality truncated at distance h from the mark. -/
theorem EndpointViolation.shifted_primitive_test {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {h κ M : ℝ} (hh : 0 ≤ h) (hκ : factorMean (reciprocalFamily a ζ) h 1 ≤ κ)
    (hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ M) :
    let q := reciprocalFamily a ζ
    1 ≤ κ^m + M + h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) := by
  have he := v.shifted_primitive_exact hm ζ hζ hh hM
  have hb := originProduct_endpoint_bound hm (reciprocalFamily a ζ) h hκ
  exact he.trans (add_le_add (add_le_add hb le_rfl) le_rfl)

/-- Convex interpolation of the mean factor modulus between two real positions. -/
theorem endpoint_factor_chord {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (u v θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    factorMean q (θ*u+(1-θ)*v) 1 ≤ θ*factorMean q u 1+(1-θ)*factorMean q v 1 := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpoint (j : Fin m) : ‖1-((θ*u+(1-θ)*v:ℝ):ℂ)*q j‖ ≤
      θ*‖1-(u:ℂ)*q j‖+(1-θ)*‖1-(v:ℂ)*q j‖ := by
    have he : 1-((θ*u+(1-θ)*v:ℝ):ℂ)*q j =
        (θ:ℂ)*(1-(u:ℂ)*q j)+((1-θ:ℝ):ℂ)*(1-(v:ℂ)*q j) := by push_cast; ring
    rw [he]
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hθ,Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
      using norm_add_le ((θ:ℂ)*(1-(u:ℂ)*q j)) (((1-θ:ℝ):ℂ)*(1-(v:ℂ)*q j))
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpoint j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  simp only [factorMean,Complex.ofReal_one,mul_one]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hs hmR.le
    _ = _ := by ring

end Borcea
