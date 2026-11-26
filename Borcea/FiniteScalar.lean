import Borcea.Scalar149
import Borcea.UniformScalar
import Mathlib.Tactic.IntervalCases

namespace Borcea

/-- The marked quadratic envelope gives a scalar disk whenever its value at
the chosen radius is at most the squared degree. -/
theorem markedBound_of_scalar_quadratic {n : ℕ} (hn : 149 ≤ n) {b : ℝ}
    (hbmax : b ≤ 6/25)
    (hcertificate : (((n : ℝ)^2 + (((n : ℝ)-1)^2-1)*b^2)/((n : ℝ)-1)^2)^(n-1)
      ≤ (n : ℝ)^2)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ b * ((∑ j, dist (z j) c)/n))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  apply MarkedBound.mono (p := 1) _ (by norm_num) hp
  let r := (∑ j, dist (z j) c) / n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn' : (149 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hrs : (∑ j, dist (z j) c) = (n : ℝ)*r := by dsimp [r]; field_simp
  change dist (z i) c ≤ b*r at hnear
  rcases hr.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero] at hnear
    have hd := le_antisymm hnear dist_nonneg
    apply markedBound_of_near_median hn z i c hm
    rw [hd,mul_zero]
    exact mul_nonneg (by norm_num) hr
  · obtain ⟨y,hy,hsum,hmedian,hdist⟩ := normalize_at_mark z i c hpos hrs hm
    let a := dist (z i) c/r
    have ha : 0 ≤ a := div_nonneg dist_nonneg hr
    have hab : a ≤ b := (div_le_iff₀ hpos).mpr hnear
    have hs := Finset.sum_erase_add Finset.univ (fun j => ‖y j‖) (Finset.mem_univ i)
    rw [hsum,hy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at hs
    have hbound := largeDegree_scalar_quadratic hn y i ha (hab.trans hbmax) hs hmedian
    have hcoeff : 0 ≤ ((n : ℝ)-1)^2 - 1 := by nlinarith [sq_nonneg ((n : ℝ)-2)]
    apply markedBound_of_normalized_product (by omega) z y i c hpos hrs hm hdist
    rw [hy]
    apply hbound.trans (le_trans _ hcertificate)
    apply pow_le_pow_left₀
    · exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hcoeff (sq_nonneg _))) (sq_nonneg _)
    · exact div_le_div_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hcoeff) _) (sq_nonneg _)

/-- The scalar radii joining the degree 150–159 and 160–169 certificates.
The endpoints of both radius intervals are included. -/
theorem degrees150_169_scalar_markedBound {n : ℕ} (hn : 150 ≤ n) (hn' : n ≤ 169)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ (if n ≤ 159 then 231/1000 else 216/1000) *
      ((∑ j, dist (z j) c)/n))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  apply markedBound_of_scalar_quadratic (by omega) _ _ z i c hm hnear hp
  · split_ifs <;> norm_num
  · interval_cases n <;> norm_num

end Borcea
