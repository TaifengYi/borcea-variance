import Borcea.LargeAngularClosureTrace

namespace Borcea
open BorceaVariance

/-- On the median scalar disk, the ordinary product gives an upper bound
on the logarithm of the critical-distance product at the marked zero. -/
theorem EndpointViolation.inner_log_product_upper {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 6/25) :
    let D := ‖(rootPoly z).derivative.eval (z i)‖/((m:ℝ)+1)
    2*Real.log D ≤ (m:ℝ)*Real.log (1+a^2) + 2-2*Real.log ((m:ℝ)+1) := by
  let T := ‖(rootPoly z).derivative.eval (z i)‖
  have hT : 0 < T := norm_pos_iff.mpr v.simple
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hsum := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  rw [v.total,v.mark_eq,Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le] at hsum
  have hp := largeDegree_scalar_quadratic (by omega : 149 ≤ m+1) z i v.radius_pos.le ha hsum v.median
  have he : T = ∏ j ∈ Finset.univ.erase i, dist (a:ℂ) (z j) := by
    dsimp only [T]
    rw [derivative_eval_mark,norm_prod]
    simp only [v.mark_eq,dist_eq_norm]
  rw [← he] at hp
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.add_sub_cancel] at hp
  let B := (((m:ℝ)+1)^2+((m:ℝ)^2-1)*a^2)/(m:ℝ)^2
  change T^2 ≤ B^m at hp
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg
      (by nlinarith [sq_nonneg ((m:ℝ)-1)]) (sq_nonneg _))) (sq_nonneg _)
  have hbu : B ≤ (((m:ℝ)+1)/(m:ℝ))^2*(1+a^2) := by
    dsimp [B]; rw [div_pow,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (sq_pos_of_pos mp)]
    nlinarith [mul_nonneg mp.le (sq_nonneg a),sq_nonneg a]
  have h := Real.log_le_log (sq_pos_of_pos hT) (hp.trans (pow_le_pow_left₀ hB hbu m))
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  have hr := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/(m:ℝ) by positivity)
  have hratio : (m:ℝ)*(((m:ℝ)+1)/(m:ℝ)-1)=1 := by field_simp; ring
  have hlog := mul_le_mul_of_nonneg_left hr mp.le
  change 2*Real.log (T/((m:ℝ)+1)) ≤ _
  rw [Real.log_div hT.ne' (by positivity)]
  push_cast at h
  linarith only [h,hlog,hratio]

/-- The reciprocal second moment on the inner disk approaches one as the
mark approaches the median. The strictly positive degree correction is
retained for use at the inner edge of the angular cover. -/
theorem EndpointViolation.inner_reciprocal_moment {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 6/25) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    2*(Real.log ((m:ℝ)+1)-1) ≤ (m:ℝ)*
      (secondMoment (reciprocalFamily a ζ) - 1 + Real.log (1+a^2)) := by
  obtain ⟨_,_,h⟩ := v.small_signed_trace (by omega) (by linarith) ζ hζ
  have hb := v.inner_log_product_upper hm ha
  dsimp only at h hb
  linarith only [h,hb]

end Borcea
