import Borcea.FiniteExclusions

/-! The radial variance refinement in native tests 8 and 15. The energy
identity is due to Teng Zhang; the closed separation hypothesis includes
critical points on the normalization circle. -/

namespace Borcea.FiniteExclusions
open BorceaVariance

/-- When the lower reciprocal second moment is close to one, each reciprocal
has a definite lower norm, giving a better critical-variance cap. -/
theorem radial_variance_cap {m : ℕ} (hm : 0 < m) (a : ℝ) (ζ : Fin m → ℂ)
    (hcent : ∑ j, ζ j = 0) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) (l : ℝ)
    (hl : l ≤ secondMoment (reciprocalFamily a ζ)) (hden : 0 < 1-(m:ℝ)*(1-l)) :
    secondMoment ζ ≤ 1+(1-l)/(1-(m:ℝ)*(1-l))-a^2 := by
  let q := reciprocalFamily a ζ
  let D := 1-(m:ℝ)*(1-l)
  let d := fun j => 1-‖q j‖^2
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd j : 0 ≤ d j := by
    have hj : ‖q j‖ ≤ 1 := by
      rw [show q j = ((a:ℂ)-ζ j)⁻¹ from rfl,norm_inv]
      exact inv_le_one_of_one_le₀ (hf j)
    dsimp [d]
    nlinarith [norm_nonneg (q j)]
  have hdSum : (∑ j, d j) ≤ (m:ℝ)*(1-l) := (reciprocal_weight_sum hm a ζ).le.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1) hm'.le)
  have hb j : D ≤ ‖q j‖^2 := by
    have he := (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ j)).trans hdSum
    dsimp [d,D] at *
    linarith
  have hinv j : ‖(q j)⁻¹‖^2 ≤ 1+d j/D := by
    have hp : 0 < ‖q j‖^2 := lt_of_lt_of_le hden (hb j)
    have hn : ‖q j‖ ≠ 0 := fun hz => by simp [hz] at hp
    rw [norm_inv,inv_pow,show (‖q j‖^2)⁻¹ = 1+d j/‖q j‖^2 by
      dsimp [d]; field_simp [hn]; ring]
    exact add_le_add_right (div_le_div_of_nonneg_left (hd j) hden (hb j)) 1
  have henergy : (∑ j, ‖(q j)⁻¹‖^2) = (m:ℝ)*(a^2+secondMoment ζ) := by
    simpa only [q,reciprocalFamily,inv_inv] using centered_shift_energy hm ζ hcent a
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hinv j)
  rw [henergy,Finset.sum_add_distrib, ← Finset.sum_div] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have hupper := hs.trans (add_le_add_right (div_le_div_of_nonneg_right hdSum hden.le) _)
  have hfinal : a^2+secondMoment ζ ≤ 1+(1-l)/D := by
    apply (mul_le_mul_iff_right₀ hm').mp
    convert hupper using 1 <;> ring
  linarith

/-- Rational bound for the critical second moment from a lower box corner. -/
def Box.radialCap (b : Box) (m : ℕ) : ℚ := 1+(1-b.sl)/(1-(m:ℚ)*(1-b.sl))-b.al^2

/-- Exact closed-box version of the radial branch and its use in the
reciprocal Cauchy rejection rules. -/
def Box.radialRejects (b : Box) (m : ℕ) : Bool := decide
  (0 ≤ b.al ∧ 0 < 1-(m:ℚ)*(1-b.sl) ∧ (b.radialCap m < 0 ∨ b.rejects (b.radialCap m)))

theorem radial_box_sound {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) (ζ : Fin m → ℂ)
    (hcent : ∑ j, ζ j = 0) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) (b : Box)
    (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))) :
    b.radialRejects m = false := by
  unfold Box.radialRejects
  rw [decide_eq_false_iff_not]
  rintro ⟨hal,hd,he⟩
  have h := radial_variance_cap hm a ζ hcent hf b.sl hb.2.2.2.2.1 (by exact_mod_cast hd)
  have hCap : secondMoment ζ ≤ (b.radialCap m:ℝ) := by
    simp only [Box.radialCap,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_mul,
      Rat.cast_natCast,Rat.cast_pow]
    linarith [pow_le_pow_left₀ (by exact_mod_cast hal : 0 ≤ (b.al:ℝ)) hb.1 2]
  rcases he with hneg | hre
  · have hn : 0 ≤ secondMoment ζ := QuadraticTangZhang.secondMoment_nonneg ζ
    exact (not_lt_of_ge (hn.trans hCap)) (by exact_mod_cast hneg)
  · exact Bool.noConfusion (hre.symm.trans (box_sound (feasible_of_critical_family hm a ha ζ hcent hf hCap) hb))

/-- The radial rule interpreted directly at the roots of a normalized polynomial. -/
theorem physical_radial_box_sound {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (a : ℝ) (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (ζ : Fin (n-1) → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (b : Box) (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))) :
    b.radialRejects (n-1) = false := by
  apply radial_box_sound (by omega) a ha ζ _ _ b hb
  · have hdeg : (rootPoly z).natDegree = n := by simp [rootPoly]
    have hcent : (rootPoly z).roots.sum = 0 := by
      simpa only [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn]
    have hs := critical_root_sum_zero (rootPoly z) (by simpa only [hdeg] using hn) hcent
    rw [← hζ] at hs
    simpa only [Multiset.sum_coe, List.sum_ofFn] using hs
  · intro j
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hj)

end Borcea.FiniteExclusions
