import Borcea.UniformScalar
import Mathlib.Analysis.Complex.AbsMax

/-! The maximum-modulus extension of the scalar disk and the lower bound
`Y > 7` from `modules/current/structure/scalar_Y69.md`, in degrees at least 149. -/

namespace Borcea

private theorem median_mul {n : ℕ} (z : Fin n → ℂ) {u : ℂ} (hu : u ≠ 0)
    (hm : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d) (d : ℂ) :
    (∑ j, ‖u * z j‖) ≤ ∑ j, dist (u * z j) d := by
  have hdist (j : Fin n) : dist (u * z j) d = ‖u‖ * dist (z j) (d/u) := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_mul, mul_sub, mul_comm u (d/u), div_mul_cancel₀ _ hu]
  simp_rw [norm_mul, hdist, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)

private theorem product_maximum_modulus {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (A : ℂ) {M : ℝ}
    (hbound : ∀ v : ℂ, ‖v‖ = 1 → (∏ j ∈ s, dist A (v * z j)) ≤ M) :
    ∀ v : ℂ, ‖v‖ ≤ 1 → (∏ j ∈ s, dist A (v * z j)) ≤ M := by
  let f := fun v : ℂ => ∏ j ∈ s, (A - v * z j)
  have hf : Differentiable ℂ f := by dsimp [f]; fun_prop
  have hnorm (v : ℂ) : ‖f v‖ = ∏ j ∈ s, dist A (v * z j) := by simp [f, norm_prod, dist_eq_norm]
  intro v hv
  rw [← hnorm]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball hf.diffContOnCl
  · intro w hw
    rw [hnorm]
    apply hbound
    simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hw
  · rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    simpa using hv

/-- Continue any uniform boundary estimate for the unmarked product outside
the scalar disk using the maximum modulus principle. -/
theorem scalar_product_radial_of_boundary {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) {a A M : ℝ} (hA : 0 < A) (hA1 : A ≤ 1) (hAa : A ≤ a) (hM : 1 ≤ M)
    (hboundary : ∀ y : Fin n → ℂ, (∑ j ∈ Finset.univ.erase i, ‖y j‖) + A = n →
      (∀ d : ℂ, (∑ j, ‖y j‖) ≤ ∑ j, dist (y j) d) →
      (∏ j ∈ Finset.univ.erase i, dist (A:ℂ) (y j)) ≤ M)
    (hmark : z i = (a : ℂ))
    (htot : (∑ j, ‖z j‖) = n)
    (hm : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d) :
    (A/a)^(n-1) * (∏ j ∈ Finset.univ.erase i, dist (z i) (z j)) ≤ M := by
  classical
  let S := Finset.univ.erase i
  let B : ℝ := ∑ j ∈ S, ‖z j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ha := hA.trans_le hAa
  have hsum := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  rw [htot, hmark, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hsum
  change B + a = n at hsum
  have hc : S.card = n-1 := by simp [S]
  have hp : 0 < A/a := div_pos hA ha
  have htransfer :
      (∏ j ∈ S, dist (A : ℂ) ((A/a : ℝ) * z j)) =
      (A/a)^(n-1) * (∏ j ∈ S, dist (z i) (z j)) := by
    rw [← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hfac : ((A/a : ℝ) : ℂ) * ((a : ℂ)-z j) =
        (A : ℂ) - ((A/a : ℝ) : ℂ)*z j := by
      rw [mul_sub, ← Complex.ofReal_mul, div_mul_cancel₀ _ ha.ne']
    rw [hmark, dist_eq_norm, dist_eq_norm, ← hfac, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  change (A/a)^(n-1) * (∏ j ∈ S, dist (z i) (z j)) ≤ _
  rw [← htransfer]
  rcases hB.eq_or_lt with hz | hBpos
  · have hzero (j) (hj : j ∈ S) : z j = 0 := by
      apply norm_eq_zero.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ S) => norm_nonneg (z k))).mp hz.symm j hj
    calc
      _ = ∏ _j ∈ S, A := Finset.prod_congr rfl fun j hj => by simp [hzero j hj, abs_of_pos hA]
      _ ≤ 1 := by rw [Finset.prod_const]; exact pow_le_one₀ hA.le hA1
      _ ≤ _ := hM
  · let k := ((n : ℝ)-A)/B
    have hk : 1 ≤ k := by dsimp [k]; rw [le_div_iff₀ hBpos]; linarith
    have hkp : 0 < k := by linarith
    have hinside : A/a/k ≤ 1 := by
      rw [div_le_one hkp]
      exact ((div_le_one ha).mpr hAa).trans hk
    have hbound (v : ℂ) (hv : ‖v‖ = 1) :
        (∏ j ∈ S, dist (A : ℂ) (v * ((k : ℂ) * z j))) ≤ M := by
      let u := v * (k : ℂ)
      have hu : ‖u‖ = k := by simp [u, hv, abs_of_pos hkp]
      have humn : u ≠ 0 := fun e => by rw [e, norm_zero] at hu; linarith
      have hsum' : (∑ j ∈ S, ‖u*z j‖) + A = n := by
        simp_rw [norm_mul, hu, ← Finset.mul_sum]
        change k * B + A = n
        rw [show k*B = (n : ℝ)-A from div_mul_cancel₀ _ hBpos.ne']; ring
      have h := hboundary (fun j => u*z j) hsum' (median_mul z humn hm)
      simpa only [u,mul_assoc] using h
    have h := product_maximum_modulus S (fun j => (k : ℂ)*z j) (A : ℂ) hbound
      ((A/a/k : ℝ) : ℂ) (by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hp hkp)] using hinside)
    have he (j : Fin n) : ((A/a/k : ℝ) : ℂ)*((k : ℂ)*z j) = ((A/a : ℝ) : ℂ)*z j := by
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hkp.ne']
    simpa only [he] using h

/-- Radial continuation of the uniform product estimate beyond the small disk. -/
theorem scalar_product_radial_extension {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) {a A : ℝ} (hA : 0 < A) (hAa : A ≤ a)
    (hcut : ((n : ℝ)-1)*A^2 ≤ 7) (hmark : z i = (a : ℂ))
    (htot : (∑ j, ‖z j‖) = n)
    (hm : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d) :
    (A/a)^(n-1) * (∏ j ∈ Finset.univ.erase i, dist (z i) (z j)) ≤ Real.exp 5 := by
  have hn' : (149:ℝ) ≤ n := by exact_mod_cast hn
  apply scalar_product_radial_of_boundary z i hA _ hAa (Real.one_le_exp (by norm_num))
    _ hmark htot hm
  · by_contra! hh
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hh.le 2
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-2 by linarith) (sub_nonneg.mpr hsq)]
  · intro y hy hr
    have h := largeDegree_scalar_product_bound hn y i hA.le hcut hy hr
    nlinarith only [h,Real.exp_pos 5]

/-- A strict upper bound on the rescaled unmarked product gives a lower bound
on the full reciprocal critical mass, independent of the angular parameters. -/
theorem critical_mass_of_scaled_product {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    {a A : ℝ} (hap : 0 < a) (hA : 0 ≤ A)
    (hreg : (rootPoly z).derivative.eval (z i) ≠ 0)
    (hrad : (A/a)^(n-1)*(∏ j ∈ Finset.univ.erase i, dist (z i) (z j)) < n) :
    ((n:ℝ)-1)*A^2 < a^2*((rootPoly z).derivative.roots.map
      (fun w => ((dist (z i) w)^2)⁻¹)).sum := by
  let m : ℝ := (n:ℝ)-1
  let D := ‖(rootPoly z).derivative.eval (z i)‖ / n
  let T := ((rootPoly z).derivative.roots.map (fun w => ((dist (z i) w)^2)⁻¹)).sum
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hmp : 0 < m := by dsimp [m]; linarith
  have hnpos : 0 < (n:ℝ) := by linarith
  have hcast : ((n-1 : ℕ) : ℝ) = m := by dsimp [m]; rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hD : 0 < D := div_pos (norm_pos_iff.mpr hreg) hnpos
  have hnorm : ‖(rootPoly z).derivative.eval (z i)‖ =
      ∏ j ∈ Finset.univ.erase i, dist (z i) (z j) := by
    simp [derivative_eval_mark, norm_prod, dist_eq_norm]
  have hunit : (A/a)^(n-1)*D < 1 := by
    dsimp [D]; rw [hnorm, ← mul_div_assoc, div_lt_one hnpos]; exact hrad
  have hg := reciprocal_second_moment_lower (by omega : 2 ≤ n) z (z i)
  change (D^2)⁻¹ ≤ (T / ((n-1 : ℕ) : ℝ))^(n-1) at hg
  rw [hcast] at hg
  have hsq : ((A/a)^2)^(n-1) < (D^2)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (sq_pos_of_pos hD)]
    have he : ((A/a)^2)^(n-1) * D^2 = ((A/a)^(n-1)*D)^2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
    rw [he]
    exact (pow_lt_pow_left₀ hunit (by positivity) (by decide : 2 ≠ 0)).trans_eq (one_pow _)
  have hT : 0 ≤ T := Multiset.sum_nonneg (by
    intro t ht
    obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp ht
    positivity)
  have hs : (A/a)^2 < T/m := by
    by_contra! he
    exact (hsq.trans_le hg).not_ge (pow_le_pow_left₀ (div_nonneg hT hmp.le) he _)
  rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hap) hmp] at hs
  change m*A^2 < a^2*T
  linarith

/-- Every strict violation in normalized geometric-median coordinates has
`Y = a² ∑ |a-ξ|⁻² > 7`, with critical roots counted with multiplicity. -/
theorem critical_mass_gt_seven {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (hmark : z i = (a : ℂ))
    (htot : (∑ j, ‖z j‖) = n)
    (hm : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 < dist (z i) w) :
    7 < a^2 * ((rootPoly z).derivative.roots.map
      (fun w => ((dist (z i) w)^2)⁻¹)).sum := by
  classical
  let m : ℝ := (n : ℝ)-1
  let A := Real.sqrt (7/m)
  have hn' : (149 : ℝ) ≤ n := by exact_mod_cast hn
  have hmp : 0 < m := by dsimp [m]; linarith
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos (by norm_num) hmp)
  have hAsq : m*A^2 = 7 := by
    rw [show A^2=7/m from Real.sq_sqrt (by positivity), mul_comm, div_mul_cancel₀ _ hmp.ne']
  have hAa : A < a := by
    by_contra! hsmall
    have hcut := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hsmall 2) hmp.le).trans_eq hAsq
    have hP := largeDegree_scalar_product hn z i ha hcut hmark htot hm
    obtain ⟨w,hw,hclose⟩ := critical_in_disk_of_product (by omega : 2 ≤ n) z i
      (by norm_num : (0 : ℝ) ≤ 1) (by simp only [one_pow, mul_one]; nlinarith)
    exact (hsep w hw).not_ge hclose
  have hreg : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro he
    have hbad := hsep (z i) he
    rw [dist_self] at hbad
    linarith
  have hrad := (scalar_product_radial_extension hn z i hA hAa.le hAsq.le hmark htot hm).trans_lt
    (exp_five_lt_149.trans_le hn')
  rw [← hAsq]
  exact critical_mass_of_scaled_product (by omega) z i (hA.trans hAa) hA.le hreg hrad

end Borcea
