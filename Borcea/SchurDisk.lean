import Borcea.Rouche
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

/-! Schur–Cohn reduction for zeros outside the closed unit disk. -/

namespace Borcea

open Polynomial Metric
open scoped ComplexConjugate

noncomputable def schurReflect (m : ℕ) (F : ℂ[X]) : ℂ[X] := (F.map (starRingEnd ℂ)).reflect m

noncomputable def schurStep (m : ℕ) (F : ℂ[X]) : ℂ[X] :=
  C (conj (F.coeff 0))*F - C (F.coeff m)*schurReflect m F

def zeroFreeUnitDisk (F : ℂ[X]) : Prop := ∀ z : ℂ, ‖z‖ ≤ 1 → F.eval z ≠ 0

theorem norm_eval_schurReflect {m : ℕ} {F : ℂ[X]} (hF : F.natDegree ≤ m)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖(schurReflect m F).eval z‖ = ‖F.eval z‖ := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  let _ : Invertible (conj z) := invertibleOfNonzero (by simpa using hz0)
  have hm : (F.map (starRingEnd ℂ)).natDegree ≤ m := (natDegree_map_le ..).trans hF
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) (conj z) m (F.map (starRingEnd ℂ)) hm
  have hinv : (⅟(conj z)) = z := by rw [invOf_eq_inv,← Complex.inv_eq_conj hz,inv_inv]
  rw [hinv] at h
  change (schurReflect m F).eval z*(conj z)^m = (F.map (starRingEnd ℂ)).eval (conj z) at h
  rw [eval_map_apply] at h
  simpa only [norm_mul,norm_pow,Complex.norm_conj,hz,one_pow,mul_one] using congrArg norm h

theorem coeff_schurStep {m k : ℕ} (F : ℂ[X]) (hk : k ≤ m) :
    (schurStep m F).coeff k = conj (F.coeff 0)*F.coeff k -
      F.coeff m*conj (F.coeff (m-k)) := by
  simp [schurStep,schurReflect,coeff_reflect,revAt_le hk]

theorem natDegree_schurStep_le {m : ℕ} (hm : 0 < m) (F : ℂ[X]) (hdeg : F.natDegree ≤ m) :
    (schurStep m F).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases he : j=m
  · subst j; simp [coeff_schurStep,mul_comm]
  · have hjm : m < j := by omega
    simp [schurStep,schurReflect,coeff_reflect,revAt_eq_self_of_lt hjm,
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hjm)]

private theorem prod_norm_gt_one (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, 1 < ‖z‖) : 1 < (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    by_cases he : s=0
    · subst s; simpa using hz
    · have ht := ih he (fun w hw => h w (Multiset.mem_cons_of_mem hw))
      simpa using (one_lt_mul_of_lt_of_le hz ht.le)

theorem schur_top_lt_constant {m : ℕ} (hm : 0 < m) (F : ℂ[X]) (hdeg : F.natDegree ≤ m)
    (hfree : zeroFreeUnitDisk F) : ‖F.coeff m‖ < ‖F.coeff 0‖ := by
  have hc := hfree 0 (by simp)
  rw [← coeff_zero_eq_eval_zero] at hc
  rcases hdeg.lt_or_eq with hdeg|he
  · simpa [coeff_eq_zero_of_natDegree_lt hdeg] using norm_pos_iff.mpr hc
  have hp : F ≠ 0 := by intro he; simp [he] at hc
  have hs := IsAlgClosed.splits F
  have hne : F.roots ≠ 0 := by
    intro h
    have hf := hs.natDegree_eq_card_roots
    rw [h] at hf
    simp at hf
    omega
  have hprod := prod_norm_gt_one F.roots hne (fun z hz => lt_of_not_ge
    (fun hle => hfree z hle (isRoot_of_mem_roots hz)))
  have hid := congrArg norm (hs.eval_eq_prod_roots 0)
  have hmap := map_multiset_prod (normHom (α := ℂ)) (F.roots.map (fun z => -z))
  simp at hmap
  simp only [zero_sub,norm_mul,← coeff_zero_eq_eval_zero] at hid
  rw [← he,← leadingCoeff, hid]
  rw [show ‖(F.roots.map (fun z => -z)).prod‖ = (F.roots.map (fun z => ‖z‖)).prod by
    simpa [Function.comp_def] using hmap]
  exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)) hprod

private theorem norm_schur_error {m : ℕ} {F : ℂ[X]} (hdeg : F.natDegree ≤ m)
    {z : ℂ} (hz : ‖z‖=1) :
    ‖(schurStep m F).eval z-(C (conj (F.coeff 0))*F).eval z‖ = ‖F.coeff m‖*‖F.eval z‖ := by
  simp [schurStep,norm_eval_schurReflect hdeg hz]

/-- One Schur–Cohn step, including the converse even for a zero on the circle. -/
theorem schur_zeroFree_iff {m : ℕ} (hm : 0 < m) (F : ℂ[X]) (hdeg : F.natDegree ≤ m) :
    zeroFreeUnitDisk F ↔ ‖F.coeff m‖ < ‖F.coeff 0‖ ∧ zeroFreeUnitDisk (schurStep m F) := by
  let G := schurStep m F
  let H := C (conj (F.coeff 0))*F
  have hH (z : ℂ) : ‖H.eval z‖ = ‖F.coeff 0‖*‖F.eval z‖ := by simp [H]
  have hdG := G.differentiable.differentiableOn (s := closedBall 0 1)
  have hdH := H.differentiable.differentiableOn (s := closedBall 0 1)
  constructor
  · intro hf
    have hlt := schur_top_lt_constant hm F hdeg hf
    refine ⟨hlt,?_⟩
    have hpos : F.coeff 0 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
    have hno (z : ℂ) (hz : z ∈ closedBall 0 1) : H.eval z ≠ 0 := by
      simpa [H,hpos] using hf z (by simpa [mem_closedBall] using hz)
    have hbound (z : ℂ) (hz : z ∈ sphere 0 1) : ‖G.eval z-H.eval z‖ < ‖H.eval z‖ := by
      have hz' : ‖z‖=1 := by simpa [mem_sphere] using hz
      rw [norm_schur_error hdeg hz',hH]
      exact mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr (hf z hz'.le))
    intro z hz
    exact disk_zero_exclusion zero_lt_one hdG hdH hno hbound z (by simpa [mem_closedBall] using hz)
  · rintro ⟨hlt,hf⟩ z hz hzero
    have hbound (w : ℂ) (hw : w ∈ sphere 0 1) : ‖G.eval w-H.eval w‖ ≤ ‖H.eval w‖ := by
      have hw' : ‖w‖=1 := by simpa [mem_sphere] using hw
      rw [norm_schur_error hdeg hw',hH]
      exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
    obtain ⟨w,hw,hw0⟩ := disk_zero_inclusion zero_lt_one hdG hdH hbound
      (by simpa [mem_closedBall] using hz : z ∈ closedBall 0 1) (show H.eval z = 0 by simp [H,hzero])
    exact hf w (by simpa [mem_closedBall] using hw) hw0

theorem schur_constant (m : ℕ) (F : ℂ[X]) :
    (schurStep m F).coeff 0 = ((‖F.coeff 0‖^2 - ‖F.coeff m‖^2 : ℝ) : ℂ) := by
  rw [coeff_schurStep _ (Nat.zero_le _), Nat.sub_zero, mul_comm (F.coeff m),
    ← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self]
  simp [Complex.normSq_eq_norm_sq]

theorem linear_zeroFree_iff (F : ℂ[X]) (hdeg : F.natDegree ≤ 1) :
    zeroFreeUnitDisk F ↔ ‖F.coeff 1‖ < ‖F.coeff 0‖ := by
  refine ⟨schur_top_lt_constant (by decide) F hdeg, fun h => ?_⟩
  apply (schur_zeroFree_iff (by decide) F hdeg).mpr
  refine ⟨h,fun z _ => ?_⟩
  have he := eq_C_of_natDegree_le_zero (natDegree_schurStep_le (by decide) F hdeg)
  rw [he,eval_C,schur_constant,Complex.ofReal_ne_zero]
  exact sub_ne_zero.mpr (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)).ne'

/-- Strict Schur–Cohn coefficient tests for a cubic, including degenerate
quadratic, linear, and constant inputs. The coefficients are in ascending order. -/
theorem cubic_schur_cohn_iff (p₀ p₁ p₂ p₃ : ℂ) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → p₀ + p₁*z + p₂*z^2 + p₃*z^3 ≠ 0) ↔
    let Δ₀ := ‖p₀‖^2 - ‖p₃‖^2
    let E := conj p₀*p₂ - p₃*conj p₁
    let B := conj p₀*p₁ - p₃*conj p₂
    let Δ₁ := Δ₀^2 - ‖E‖^2
    0 < Δ₀ ∧ 0 < Δ₁ ∧ ‖(Δ₀:ℂ)*B-E*conj B‖^2 < Δ₁^2 := by
  let F : ℂ[X] := C p₀ + C p₁*X + C p₂*X^2 + C p₃*X^3
  let G := schurStep 3 F
  let H := schurStep 2 G
  let D := ‖p₀‖^2-‖p₃‖^2
  let E := conj p₀*p₂ - p₃*conj p₁
  let B := conj p₀*p₁ - p₃*conj p₂
  let T := D^2-‖E‖^2
  change _ ↔ 0<D ∧ 0<T ∧ ‖(D:ℂ)*B-E*conj B‖^2 < T^2
  have hF : F.natDegree ≤ 3 := by dsimp [F]; compute_degree
  have hG : G.natDegree ≤ 2 := natDegree_schurStep_le (by decide) F hF
  have hH : H.natDegree ≤ 1 := natDegree_schurStep_le (by decide) G hG
  have c₀ : F.coeff 0 = p₀ := by simp [F]
  have c₁ : F.coeff 1 = p₁ := by simp [F,coeff_C_mul,coeff_X_pow]
  have c₂ : F.coeff 2 = p₂ := by simp [F,coeff_C_mul,coeff_X_pow]
  have c₃ : F.coeff 3 = p₃ := by simp [F,coeff_C_mul,coeff_X_pow]
  have g₀ : G.coeff 0 = (D:ℂ) := by rw [schur_constant,c₀,c₃]
  have g₁ : G.coeff 1 = B := by rw [coeff_schurStep _ (by decide : 1 ≤ 3),c₀,c₁,c₂,c₃]
  have g₂ : G.coeff 2 = E := by rw [coeff_schurStep _ (by decide : 2 ≤ 3),c₀,c₁,c₂,c₃]
  have h₀ : H.coeff 0 = (T:ℂ) := by rw [schur_constant,g₀,g₂]; simp [T]
  have h₁ : H.coeff 1 = (D:ℂ)*B-E*conj B := by
    rw [coeff_schurStep _ (by decide : 1 ≤ 2),g₀,g₂,g₁]; simp
  have ht : (∀ z : ℂ, ‖z‖ ≤ 1 → p₀+p₁*z+p₂*z^2+p₃*z^3 ≠ 0) ↔ zeroFreeUnitDisk F := by
    simp [zeroFreeUnitDisk,F]
  rw [ht,schur_zeroFree_iff (by decide) F hF,schur_zeroFree_iff (by decide) G hG,
    linear_zeroFree_iff H hH,c₀,c₃,g₀,g₂,h₀,h₁,Complex.norm_real,Complex.norm_real]
  change (‖p₃‖ < ‖p₀‖ ∧ ‖E‖ < |D| ∧ ‖(D:ℂ)*B-E*conj B‖ < |T|) ↔ _
  have hD : ‖p₃‖ < ‖p₀‖ ↔ 0 < D := by
    dsimp [D]
    rw [sub_pos,sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [hD]
  refine and_congr_right fun h => ?_
  rw [abs_of_pos h]
  have hT : ‖E‖ < D ↔ 0 < T := by
    dsimp [T]; rw [sub_pos,sq_lt_sq₀ (norm_nonneg _) h.le]
  rw [hT]
  refine and_congr_right fun ht => ?_
  rw [abs_of_pos ht,sq_lt_sq₀ (norm_nonneg _) ht.le]

end Borcea
