import Borcea.Normalization
import Borcea.MedianDirection

/-! Ordinary radial dispersion, geometric-median centroid drift, and their
joint product cost in the inherited signed near-median estimates. -/

namespace Borcea

private theorem product_radial_dispersion_bounds {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hsum : ∑ j, r j = n) :
    (n:ℝ)*(∏ j,r j)^2*((∑ j, |r j-1|)/(n:ℝ))^2 ≤ 2 ∧
      ((∑ j, |r j-1|)/(n:ℝ))^2 ≤ 16*(1-∏ j,r j) ∧
      (∏ j,r j)^2 ≤ Real.exp (-(n:ℝ)*((∑ j, |r j-1|)/(n:ℝ))^2/2) := by
  let t (j : Fin n) := Real.sqrt (r j)
  let u := (∑ j, t j)/(n:ℝ)
  let Ω := (∑ j, |r j-1|)/(n:ℝ)
  let M := ∏ j,r j
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht0 j : 0 ≤ t j := Real.sqrt_nonneg _
  have ht2 j : (t j)^2 = r j := Real.sq_sqrt (hr j)
  have hu0 : 0 ≤ u := div_nonneg (Finset.sum_nonneg fun j _ => ht0 j) hnR.le
  have hus : ∑ j, t j = (n:ℝ)*u := by dsimp [u]; field_simp
  have om : ∑ j, |r j-1| = (n:ℝ)*Ω := by dsimp [Ω]; field_simp
  have he (b : ℝ) : ∑ j, (t j+b)^2 = (n:ℝ)*(1+2*b*u+b^2) := by
    simp_rw [show ∀ j, (t j+b)^2=r j+2*b*t j+b^2 by intro j; rw [← ht2 j]; ring]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hus,hsum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hl : ∑ j, |t j-1|^2 = (n:ℝ)*(2-2*u) := by
    simp_rw [sq_abs,sub_eq_add_neg]
    rw [he]; ring
  have hh : ∑ j, (t j+1)^2 = (n:ℝ)*(2+2*u) := by
    rw [he]; ring
  have hle : u ≤ 1 := by
    have h : 0 ≤ ∑ j, |t j-1|^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hl] at h
    linarith [nonneg_of_mul_nonneg_right h hnR]
  have hac (j : Fin n) : |t j-1| * (t j+1) = |r j-1| := by
    rw [← abs_of_nonneg (show 0 ≤ t j+1 by linarith [ht0 j]),← abs_mul,← ht2 j]
    congr 1; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |t j-1|) (fun j => t j+1)
  simp only [hac,hl,hh,om] at hcs
  have hΩ : Ω^2 ≤ 8*(1-u) := by
    rw [mul_pow] at hcs
    have he' : (n:ℝ)*(2-2*u)*((n:ℝ)*(2+2*u)) = (n:ℝ)^2*((2-2*u)*(2+2*u)) := by ring
    rw [he'] at hcs
    have hs' := (mul_le_mul_iff_right₀ (sq_pos_of_pos hnR)).mp hcs
    nlinarith [sq_nonneg (1-u)]
  have hprod := prod_le_mean_pow Finset.univ t (by simpa using hn) (fun j _ => ht0 j)
  simp only [Finset.card_univ,Fintype.card_fin] at hprod
  change (∏ j,t j) ≤ u^n at hprod
  have hid : M^2 = (∏ j,t j)^4 := by
    have hs : (∏ j,t j)^2 = M := by rw [← Finset.prod_pow]; simp only [ht2,M]
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hs]
  have hM : M^2 ≤ Real.exp (-4*(n:ℝ)*(1-u)) := by
    rw [hid]
    have hou : u ≤ Real.exp (u-1) := by linarith [Real.add_one_le_exp (u-1)]
    have p := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => ht0 j)
      (hprod.trans (pow_le_pow_left₀ hu0 hou n)) 4
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at p
    apply p.trans_eq; congr 1; push_cast; ring
  let x := 4*(n:ℝ)*(1-u)
  have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx' : Real.exp (-x)*x ≤ 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_one (Real.exp_pos _)]
    exact hx
  have hh₁ := mul_le_mul hM hΩ (sq_nonneg Ω) (Real.exp_pos _).le
  have hh₂ := mul_le_mul_of_nonneg_left hh₁ hnR.le
  dsimp only [x] at hx'
  rw [show -(4*(n:ℝ)*(1-u)) = -4*(n:ℝ)*(1-u) by ring] at hx'
  have hpu : M^2 ≤ u := by
    rw [hid]
    apply (pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => ht0 j) hprod 4).trans
    rw [←pow_mul]
    simpa using pow_le_pow_of_le_one hu0 hle (show 1 ≤ n*4 by omega)
  constructor
  · change (n:ℝ)*M^2*Ω^2 ≤ _
    linarith only [hh₂,hx']
  · constructor
    · change Ω^2 ≤ 16*(1-M)
      nlinarith only [hΩ,hpu,sq_nonneg (1-M)]
    · apply hM.trans (Real.exp_le_exp.mpr _)
      change -4*(n:ℝ)*(1-u) ≤ -(n:ℝ)*Ω^2/2
      linarith only [mul_le_mul_of_nonneg_left hΩ hnR.le]

/-- A product close to one forces small mean absolute deviation of the
normalized radii. No logarithm is taken, including when a radius vanishes. -/
theorem product_radial_dispersion {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hsum : ∑ j, r j = n) :
    (n:ℝ)*(∏ j,r j)^2*((∑ j, |r j-1|)/(n:ℝ))^2 ≤ 2 :=
  (product_radial_dispersion_bounds hn r hr hsum).1

/-- The squared radial deviation vanishes at least linearly in the ordinary
product deficit. This estimate includes product equal to one. -/
theorem radial_dispersion_le_product_deficit {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hsum : ∑ j, r j = n) :
    ((∑ j, |r j-1|)/(n:ℝ))^2 ≤ 16*(1-∏ j,r j) :=
  (product_radial_dispersion_bounds hn r hr hsum).2.1

/-- Exponential decay of the ordinary product in the radial deviation. -/
theorem radial_product_exponential {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hsum : ∑ j, r j = n) :
    (∏ j,r j)^2 ≤ Real.exp (-(n:ℝ)*((∑ j, |r j-1|)/(n:ℝ))^2/2) :=
  (product_radial_dispersion_bounds hn r hr hsum).2.2

/-- A geometric median at zero gives an upper bound for the norm of the
centroid using only the unsigned radial deviations. -/
theorem norm_sum_le_radial_deviation {n : ℕ} (z : Fin n → ℂ)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c) :
    ‖∑ j, z j‖ ≤ ∑ j, |‖z j‖-1| := by
  obtain ⟨u,hu,hrot⟩ := exists_rotating_unit (∑ j,z j)
  have hu' : u ≠ 0 := by intro he; simp [he] at hu
  let y j := u*z j
  have hy (j) : ‖y j‖ = ‖z j‖ := by simp [y,hu]
  have hym (c : ℂ) : (∑ j, ‖y j‖) ≤ ∑ j, ‖y j-c‖ := by
    have he (j) : ‖y j-c‖ = dist (z j) (c/u) := by
      dsimp only [y]
      rw [dist_eq_norm,← one_mul ‖z j-c/u‖,← hu,← norm_mul,mul_sub,
        mul_comm u (c/u),div_mul_cancel₀ _ hu']
    simpa only [he,hy] using hm (c/u)
  obtain ⟨x,hx,hproj,hzero⟩ := median_directions y hym
  have hreal : (∑ j, (y j).re) = ‖∑ j,z j‖ := by
    rw [← Complex.re_sum,show (∑ j,y j)=u*(∑ j,z j) by simp [y,Finset.mul_sum],
      hrot,Complex.ofReal_re]
  have he (j) : (y j).re = ‖z j‖*x j := by
    rw [← hy]
    by_cases hz : y j = 0
    · simp [hz]
    rw [hproj j hz,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  rw [← hreal]
  simp_rw [he]
  calc
    _ = ∑ j, (‖z j‖-1)*x j := by simp_rw [sub_mul,one_mul]; rw [Finset.sum_sub_distrib,hzero,sub_zero]
    _ ≤ ∑ j, |‖z j‖-1| := Finset.sum_le_sum fun j _ => by
      exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hx j) (abs_nonneg (‖z j‖-1)))

end Borcea
