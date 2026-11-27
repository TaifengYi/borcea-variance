import Borcea.GaussianProduct

namespace Borcea

/-- A low-drift product has a Gaussian tail on the local interval, even past
the normalized median. This is used when the marked radius is below 9/50. -/
theorem middle_small_side_decay_sharp (s : Multiset ℂ) (hs : ∀ q ∈ s, ‖q‖≤1)
    (hM : 0 ≤ s.sum.re)
    (hQ : (81/100)*(s.map (fun q => ‖q‖^2)).sum ≤ (s.map (fun q => q^2)).sum.re)
    {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 9/50) :
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-(32/100)*u^2*(s.map (fun q => ‖q‖^2)).sum) := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q
  have hW : 0 ≤ W := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _)
  obtain ⟨e,he,he'⟩ := gaussian_product_exponent s hu hh (by norm_num : (9/50:ℝ)<1) hs
  rw [he,Complex.norm_exp,Real.exp_le_exp]
  change (A+e).re ≤ -(32/100)*u^2*W
  have hdr : A.re = -u*s.sum.re-u^2/2*Q.re := by
    dsimp only [A]
    rw [← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  rw [Complex.add_re,hdr]
  change ‖e‖ ≤ u^3/(3*(1-9/50))*W at he'
  change (81/100)*W ≤ Q.re at hQ
  norm_num at he'
  nlinarith only [Complex.re_le_norm e,he',mul_nonneg hu hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
    mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg u) hW),mul_nonneg (sq_nonneg u) hW]

/-- Local decay up to two fifths of the separation radius. -/
theorem middle_side_decay_two_fifths (s : Multiset ℂ) (hs : ∀ q ∈ s, ‖q‖≤1)
    (hM : 0 ≤ s.sum.re)
    (hQ : (81/100)*(s.map (fun q => ‖q‖^2)).sum ≤ (s.map (fun q => q^2)).sum.re)
    {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 2/5) :
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-(18/100)*u^2*(s.map (fun q => ‖q‖^2)).sum) := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q
  have hW : 0 ≤ W := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _)
  obtain ⟨e,he,he'⟩ := gaussian_product_exponent s hu hh (by norm_num : (2/5:ℝ)<1) hs
  rw [he,Complex.norm_exp,Real.exp_le_exp]
  change (A+e).re ≤ -(18/100)*u^2*W
  have hdr : A.re = -u*s.sum.re-u^2/2*Q.re := by
    dsimp only [A]
    rw [← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  rw [Complex.add_re,hdr]
  change ‖e‖ ≤ u^3/(3*(1-2/5))*W at he'
  change (81/100)*W ≤ Q.re at hQ
  norm_num at he'
  nlinarith only [Complex.re_le_norm e,he',mul_nonneg hu hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
    mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg u) hW),mul_nonneg (sq_nonneg u) hW]

theorem middle_small_side_decay (s : Multiset ℂ) (hs : ∀ q ∈ s, ‖q‖≤1)
    (hM : 0 ≤ s.sum.re)
    (hQ : (81/100)*(s.map (fun q => ‖q‖^2)).sum ≤ (s.map (fun q => q^2)).sum.re)
    {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 9/50) :
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-u^2*(s.map (fun q => ‖q‖^2)).sum/4) := by
  have h := middle_small_side_decay_sharp s hs hM hQ hu hh
  apply h.trans (Real.exp_le_exp.mpr _)
  have hw := Multiset.sum_nonneg (s:=(s.map (fun q => ‖q‖^2))) (fun x hx => by
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx
    exact sq_nonneg _)
  nlinarith only [mul_nonneg (sq_nonneg u) hw]

end Borcea
