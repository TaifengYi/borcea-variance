import Borcea.Variance
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.LinearCombination

namespace Borcea

/-- Pairing a centered coefficient vector against a root tuple with p-variance
less than one costs at most the q-power mean of the coefficients. -/
theorem holder_centered_pairing {n : ℕ} (hnat : 0 < n) {p q : ℝ}
    (hpq : p.HolderConjugate q) (z v : Fin n → ℂ) (hzero : ∑ j, v j = 0)
    (hv : variance p z < 1) :
    ‖∑ j, v j * z j‖ ≤ n * ((∑ j, ‖v j‖ ^ q) / (n : ℝ)) ^ (1 / q) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnat
  let S := ∑ j, ‖v j‖ ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hv
  have hc' : (∑ j, dist (z j) c ^ p) / (n : ℝ) < 1 := by
    have := (Real.rpow_inv_lt_iff_of_pos (by positivity) zero_le_one hpq.pos).1 hc
    simpa using this
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun (j : Fin n) _ => norm_nonneg (z j - c)) (fun (j : Fin n) _ => norm_nonneg (v j))
  calc
    _ = ‖∑ j, v j * (z j - c)‖ := by
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero]
    _ ≤ ∑ j, ‖v j * (z j - c)‖ := norm_sum_le _ _
    _ = ∑ j, ‖z j - c‖ * ‖v j‖ := by simp [mul_comm]
    _ ≤ (n : ℝ) ^ (1 / p) * S ^ (1 / q) :=
      hholder.trans <| mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by simpa [dist_eq_norm] using
          ((div_lt_iff₀ hn).1 hc').le) (by positivity [hpq.pos])) (by positivity [hS0])
    _ = n * (S / n) ^ (1 / q) := by
      have hscale : S = n * (S / n) := by field_simp
      conv_lhs => rw [hscale, Real.mul_rpow hn.le (div_nonneg hS0 hn.le),
        ← mul_assoc, ← Real.rpow_add hn]
      rw [one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]

private theorem split_pair_sum {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) {a b : Fin n} (hab : a ≠ b) :
    ∑ j, f j = f a + f b + ∑ j ∈ (Finset.univ.erase a).erase b, f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f (Finset.mem_erase.mpr ⟨hab.symm, by simp⟩),
    add_assoc]

/-- The marked pair disk used by the finite-degree certificate. The two
indices may carry the same root. The scalar parameter is unrestricted. -/
theorem marked_pair_disk {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (z : Fin n → ℂ) (hz : ∑ j, z j = 0) (hv : variance p z < 1)
    {a b : Fin n} (hab : a ≠ b) (t : ℝ) :
    ‖z b - (t : ℂ) * z a‖ ^ 2 ≤
      ((|(n : ℝ) - 1 + t| ^ q + |1 + ((n : ℝ) - 1) * t| ^ q +
        ((n : ℝ) - 2) * |1 - t| ^ q) / (n : ℝ)) ^ (2 / q) := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra! hg
    have he : a.val = b.val := by omega
    exact hab (Fin.ext he)
  have hn : 0 < (n : ℝ) := by exact_mod_cast a.pos
  let s := (Finset.univ.erase a).erase b
  have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, by simp⟩
  have hcard : s.card = n - 2 := by
    simp [s, Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Nat.sub_sub]
  let v (k : Fin n) : ℝ := if k = a then -(1 + ((n : ℝ) - 1) * t)
    else if k = b then (n : ℝ) - 1 + t else t - 1
  have va : v a = -(1 + ((n : ℝ) - 1) * t) := by simp [v]
  have vb : v b = (n : ℝ) - 1 + t := by simp [v, hab.symm]
  have vo (j : Fin n) (hj : j ∈ s) : v j = t - 1 := by
    obtain ⟨hjb, hj'⟩ := Finset.mem_erase.mp hj
    simp [v, hjb, (Finset.mem_erase.mp hj').1]
  let S := ∑ j, |v j| ^ q
  have hS : S = |(n : ℝ) - 1 + t| ^ q + |1 + ((n : ℝ) - 1) * t| ^ q +
      ((n : ℝ) - 2) * |1 - t| ^ q := by
    dsimp only [S]
    rw [split_pair_sum _ hab, va, vb, abs_neg, add_comm (|1 + _| ^ q)]
    congr 1
    calc
      _ = ∑ _j ∈ s, |t - 1| ^ q :=
        Finset.sum_congr rfl fun j hj => by rw [vo j hj]
      _ = _ := by simp [hcard, Nat.cast_sub hn2, nsmul_eq_mul, abs_sub_comm t 1]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hzero : ∑ j, v j = 0 := by
    rw [split_pair_sum _ hab, va, vb]
    have hrest : ∑ j ∈ s, v j = ∑ _j ∈ s, (t - 1) := Finset.sum_congr rfl vo
    rw [hrest]
    simp [hcard, Nat.cast_sub hn2, nsmul_eq_mul]
    ring
  have hsumz := hz
  have hid : ∑ j, (v j : ℂ) * z j = (n : ℂ) * (z b - (t : ℂ) * z a) := by
    rw [split_pair_sum _ hab, va, vb]
    have hrest : ∑ j ∈ s, (v j : ℂ) * z j = ((t - 1 : ℝ) : ℂ) * ∑ j ∈ s, z j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [vo j hj]
    rw [hrest]
    rw [split_pair_sum _ hab] at hsumz
    push_cast
    linear_combination (t - 1 : ℂ) * hsumz
  have hprod := holder_centered_pairing a.pos hpq z (fun j => (v j : ℂ))
    (by simp only [← Complex.ofReal_sum, hzero, Complex.ofReal_zero]) hv
  rw [hid, norm_mul] at hprod
  have hnorm : ‖z b - (t : ℂ) * z a‖ ≤ (S / n) ^ (1 / q) :=
    (mul_le_mul_iff_right₀ hn).mp (by simpa [S] using hprod)
  calc
    _ ≤ ((S / n) ^ (1 / q)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (S / n) ^ (2 / q) := by
      rw [← Real.rpow_mul_natCast (div_nonneg hS0 hn.le)]
      congr 1
      push_cast
      ring
    _ = _ := by rw [hS]

theorem marked_pair_disk_33_20 {n : ℕ} (z : Fin n → ℂ) (hz : ∑ j, z j = 0)
    (hv : variance (33 / 20) z < 1) {a b : Fin n} (hab : a ≠ b) (t : ℝ) :
    ‖z b - (t : ℂ) * z a‖ ^ 2 ≤
      ((|(n : ℝ) - 1 + t| ^ (33 / 13 : ℝ) + |1 + ((n : ℝ) - 1) * t| ^ (33 / 13 : ℝ) +
        ((n : ℝ) - 2) * |1 - t| ^ (33 / 13 : ℝ)) / (n : ℝ)) ^ (2 / (33 / 13 : ℝ)) :=
  marked_pair_disk (Real.holderConjugate_iff.mpr (by norm_num)) z hz hv hab t

open scoped ComplexConjugate

/-- Duality bounds the ordinary second moment by the conjugate moment. -/
theorem second_moment_dual_33_20 {n : ℕ} (hnat : 0 < n) (z : Fin n → ℂ)
    (hz : ∑ j, z j = 0) (hv : variance (33 / 20) z < 1) :
    ((∑ j, ‖z j‖ ^ 2) / (n : ℝ)) ^ (33 / 13 : ℝ) ≤
      (∑ j, ‖z j‖ ^ (33 / 13 : ℝ)) / n := by
  let U := (∑ j, ‖z j‖ ^ 2) / (n : ℝ)
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnat
  have hpq : (33 / 20 : ℝ).HolderConjugate (33 / 13) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have hpair := holder_centered_pairing hnat hpq z (fun j => conj (z j))
    (by rw [← map_sum, hz, map_zero]) hv
  have hnorm : ‖∑ j, conj (z j) * z j‖ = ∑ j, ‖z j‖ ^ 2 := by
    simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs, Complex.normSq_eq_norm_sq]
    exact abs_of_nonneg (by positivity)
  rw [hnorm] at hpair
  simp only [Complex.norm_conj] at hpair
  exact
    (Real.le_rpow_inv_iff_of_pos hU0 (by positivity) hpq.symm.pos).1
      ((div_le_iff₀ hn).2 (by simpa only [one_div, mul_comm (n : ℝ)] using hpair))

/-- The far-root test in the degree 16–18 checker. With second moment U,
every common upper bound B on the root moduli satisfies U^20 ≤ B^7. -/
theorem far_radius_33_20 {n : ℕ} (hnat : 0 < n) (z : Fin n → ℂ)
    (hz : ∑ j, z j = 0) (hv : variance (33 / 20) z < 1) {B : ℝ}
    (hB : ∀ j, ‖z j‖ ≤ B) : ((∑ j, ‖z j‖ ^ 2) / (n : ℝ)) ^ 20 ≤ B ^ 7 := by
  let U := (∑ j, ‖z j‖ ^ 2) / (n : ℝ)
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, hnat⟩)
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnat
  have hUp : U ^ (33 / 13 : ℝ) ≤ _ := second_moment_dual_33_20 hnat z hz hv
  have hmoment : (∑ j, ‖z j‖ ^ (33 / 13 : ℝ)) / (n : ℝ) ≤ U * B ^ (7 / 13 : ℝ) := by
    have hpowers (j : Fin n) :
        ‖z j‖ ^ (33 / 13 : ℝ) ≤ ‖z j‖ ^ 2 * B ^ (7 / 13 : ℝ) := by
      rw [show (33 / 13 : ℝ) = 2 + 7 / 13 by norm_num,
        Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num), Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hB j) (by norm_num))
        (sq_nonneg _)
    calc
      _ ≤ (∑ j, ‖z j‖ ^ 2 * B ^ (7 / 13 : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hpowers j) hn.le
      _ = _ := by rw [← Finset.sum_mul]; dsimp only [U]; ring
  change U ^ 20 ≤ B ^ 7
  rcases hU0.eq_or_lt with he | hu
  · rw [← he]
    simpa using pow_nonneg hB0 7
  have h := hUp.trans hmoment
  rw [show (33 / 13 : ℝ) = 1 + 20 / 13 by norm_num, Real.rpow_add hu, Real.rpow_one] at h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hU0 _) ((mul_le_mul_iff_right₀ hu).1 h) 13
  rw [← Real.rpow_mul_natCast hU0, ← Real.rpow_mul_natCast hB0] at hpow
  norm_num at hpow
  exact hpow

/-- A radius cutoff that separates the marked root from the second-moment
lower bound forces a different index outside the cutoff. -/
theorem exists_far_unmarked_33_20 {n : ℕ} (z : Fin n → ℂ)
    (hz : ∑ j, z j = 0) (hv : variance (33 / 20) z < 1)
    (a : Fin n) {B : ℝ} (ha : ‖z a‖ ≤ B)
    (hcut : B ^ 7 < ((∑ j, ‖z j‖ ^ 2) / (n : ℝ)) ^ 20) :
    ∃ j, j ≠ a ∧ B < ‖z j‖ := by
  by_contra! h
  apply hcut.not_ge
  apply far_radius_33_20 a.pos z hz hv
  intro j
  by_cases hj : j = a
  · simpa [hj] using ha
  · exact h j hj

end Borcea
