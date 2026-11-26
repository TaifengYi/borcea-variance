import Borcea.SeventeenTenths

namespace Borcea
open BorceaVariance

/-- A first centered moment bound of n gives this common radius for the
ordinary roots, independently of the trial exponent. -/
private theorem root_radius_of_moment {n : ℕ} (z : Fin n → ℂ) {e : ℝ} (he : 0 < e)
    (h : ∑ j, ‖z j‖^e ≤ n) (i : Fin n) : ‖z i‖ ≤ (n:ℝ)^e⁻¹ := by
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (Nat.cast_nonneg n) he).2
  exact (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (z j)) e)
    (Finset.mem_univ i)).trans h

theorem seventeenTenths_criticalSharp {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(17/10:ℝ) ≤ n) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^(11/7:ℝ))).sum)/(n-1:ℝ) ≤
      1 - (22/49*(n:ℝ)^(-(3/11):ℝ))*U/(n-1:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := MomentCertificate.seventeenTenths_sharpBudget z c hz hc
  have h := critical_power_deficit hn z hz (e := 11/7) (C := 1) (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hp _) (root_radius_of_moment z (by norm_num) ht) (by simpa using ht)
  rw [← Real.rpow_mul hp.le] at h
  norm_num at h ⊢
  exact h

theorem seventeenTenths_criticalSecond {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(17/10:ℝ) ≤ n) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^(41/25:ℝ))).sum)/(n-1:ℝ) ≤
      101/100 - (328/625*(n:ℝ)^(-(63/275):ℝ))*U/(n-1:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := MomentCertificate.seventeenTenths_sharpBudget z c hz hc
  have h := critical_power_deficit hn z hz (e := 41/25) (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hp _) (root_radius_of_moment z (by norm_num) ht)
    (MomentCertificate.seventeenTenths_secondBudget z c hz hc)
  rw [← Real.rpow_mul hp.le] at h
  norm_num at h ⊢
  exact h

/-- A linear factor-mean bound for any Hölder pair whose dual exponent
is at least two and whose critical moment has a known deficit. -/
theorem factor_mean_linear_of_critical_moment {m : ℕ} (hm : 0 < m) (a : ℝ) (ζ : Fin m → ℂ)
    {e f d : ℝ} (hef : e.HolderConjugate f) (hf : 2 ≤ f)
    (hfar : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) (hc : (∑ j, ‖ζ j‖^e)/(m:ℝ) ≤ 1-d) :
    let q := reciprocalFamily a ζ
    factorMean q a 1 ≤ (1-d/e)*(1-(1-secondMoment q)/f) := by
  let q := reciprocalFamily a ζ
  have he := (Real.holderConjugate_iff.mp hef).1
  have hep : 0 < e := by linarith
  have hfp : 0 < f := by linarith
  have he₀ : 0 ≤ 1/e := (one_div_pos.mpr hep).le
  have hf₀ : 0 ≤ 1/f := (one_div_pos.mpr hfp).le
  have he₁ : 1/e ≤ 1 := (div_le_one hep).2 he.le
  have hf₁ : 1/f ≤ 1 := (div_le_one hfp).2 (by linarith)
  have h₀ : 0 ≤ (∑ j, ‖ζ j‖^e)/(m:ℝ) := by positivity
  have h₁ := Real.rpow_le_rpow h₀ hc he₀
  have h₂ := rpow_one_add_le_one_add_mul_self (s := -d) (by linarith) he₀ he₁
  rw [← sub_eq_add_neg] at h₂
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have h₃ := rpow_one_add_le_one_add_mul_self (s := secondMoment q-1) (by linarith) hf₀ hf₁
  rw [add_sub_cancel] at h₃
  have h := factor_mean_holder_power hm a ζ hef hf hfar
  have h' := mul_le_mul (h₁.trans h₂) h₃ (Real.rpow_nonneg hs _)
    ((Real.rpow_nonneg h₀ _).trans (h₁.trans h₂))
  refine h.trans (h'.trans_eq ?_)
  dsimp [q]; ring

theorem seventeenTenths_factorMean {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(17/10:ℝ) ≤ n)
    (a : ℝ) (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    let q := reciprocalFamily a ζ
    factorMean q a 1 ≤ (1-(2/7*(n:ℝ)^(-(3/11):ℝ))*U/((n:ℝ)-1)) *
      (1-(4/11)*(1-secondMoment q)) := by
  have h := seventeenTenths_criticalSharp hn z c hz hc
  rw [← hζ] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
  have hn' : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [← hn'] at h
  have b := factor_mean_linear_of_critical_moment (by omega : 0 < n-1) a ζ
    (by constructor <;> norm_num : (11/7:ℝ).HolderConjugate (11/4)) (by norm_num) hf h
  rw [hn'] at b
  exact b.trans_eq (by ring)

end Borcea
