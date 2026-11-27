import Borcea.EndpointCompactMomentFloor
import Borcea.DirectBeta

namespace Borcea
open BorceaVariance

/-- The fourth-power restriction on the endpoint factor mean in the
signed moderate-radius certificate. -/
theorem EndpointViolation.factor_fourth_le_reciprocal_variance {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    (factorMean q a 1)^4 ≤ secondMoment q*(1-2*a*(mean q).re+a^2*secondMoment q) := by
  let q := reciprocalFamily a ζ
  let b (j : Fin m) := ‖(1:ℂ)-(a:ℂ)*q j‖
  let S := ∑ j,b j*‖q j‖
  let k := factorMean q a 1
  let s := secondMoment q
  let d := 1-2*a*(mean q).re+a^2*s
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hc := critical_convex_average (by omega : 2≤m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ))) (fun _ => Set.mem_univ _)
    (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at hc
  have hz : (∑ j,‖ζ j‖)≤m := by
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,
      Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,div_le_one hmR] using hc
  have hne j : (a:ℂ)-ζ j ≠ 0 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hd := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at hd
    exact norm_pos_iff.mp (zero_lt_one.trans hd)
  have hb j : b j=‖ζ j‖*‖q j‖ := by
    have he : (1:ℂ)-(a:ℂ)*q j = -(ζ j*q j) := by
      linear_combination reciprocal_product_identity a ζ hne j
    simp only [b,he,norm_neg,norm_mul]
  let u (j : Fin m) := Real.sqrt ‖ζ j‖
  have hu j : u j^2=‖ζ j‖ := Real.sq_sqrt (norm_nonneg _)
  have hb' j : u j*(u j*‖q j‖)=b j := by rw [hb,←hu]; ring
  have hs' j : (u j*‖q j‖)^2=b j*‖q j‖ := by rw [mul_pow,hu,hb]; ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun j => u j*‖q j‖)
  simp only [hb',hs',hu] at hCS
  have hS : 0≤S := Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hk : (∑j,b j)=(m:ℝ)*k := by
    simp only [k,factorMean,b,Complex.ofReal_one,mul_one,mul_div_cancel₀ _ hmR.ne']
  have h1 : ((m:ℝ)*k)^2 ≤ (m:ℝ)*S := by
    rw [←hk]
    exact hCS.trans (mul_le_mul_of_nonneg_right hz hS)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => ‖q j‖)
  have hB : (∑ j,b j^2)=(m:ℝ)*d := by
    simpa only [b,d,s,beta,Complex.ofReal_one,one_pow,mul_one] using sum_beta hm q a 1
  change S^2≤(∑j,b j^2)*(∑j,‖q j‖^2) at h2
  rw [hB,sum_sq_eq_card_mul_secondMoment hm q] at h2
  change k^4≤s*d
  apply (mul_le_mul_iff_right₀ (pow_pos hmR 4)).mp
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h1 2,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m:ℝ))]

end Borcea
