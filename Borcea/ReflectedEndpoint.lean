import Borcea.SchurDisk
import Borcea.StrictCounterexample
import Mathlib.Analysis.CStarAlgebra.Classes

/-! An alternative fixed-degree certificate problem. Schur reflection
eliminates every critical-point variable. Rational exponents in the cost
use nonnegative real roots and integer powers. -/

namespace Borcea
open Polynomial

noncomputable def schurConditions : ℕ → ℂ[X] → Prop
  | 0, F => F.coeff 0 ≠ 0
  | m+1, F => Complex.normSq (F.coeff (m+1)) < Complex.normSq (F.coeff 0) ∧
      schurConditions m (schurStep (m+1) F)

theorem schurConditions_iff {m : ℕ} (F : ℂ[X]) (hF : F.natDegree ≤ m) :
    schurConditions m F ↔ zeroFreeUnitDisk F := by
  induction m generalizing F with
  | zero =>
    have h : F = C (F.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    constructor
    · intro hf z _
      rw [h,eval_C]
      exact hf
    · intro hf
      have hh := hf 0 (by simp)
      rw [h,eval_C] at hh
      exact hh
  | succ m ih =>
    rw [schur_zeroFree_iff (by omega) F hF]
    have hd := natDegree_schurStep_le (by omega : 0 < m+1) F hF
    simpa only [schurConditions,Complex.normSq_eq_norm_sq,
      sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ih _ (by simpa using hd)]

private theorem radial_power_lift (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (r s : ℕ) (hs : 0 < s) (he : t^(2*s) = x^2) :
    t^r = x^((r:ℝ)/s) := by
  have hsR : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Nat.mul_comm,pow_mul] at he
  have ht' : t^s = x := by nlinarith [pow_nonneg ht s]
  rw [← ht', ← Real.rpow_natCast t s,← Real.rpow_mul ht]
  rw [show (s:ℝ)*((r:ℝ)/s) = r by field_simp,Real.rpow_natCast]

noncomputable def AlgebraicFailure (n r s : ℕ) : Prop :=
  ∃ (z : Fin n → ℂ) (i : Fin n) (t : Fin n → ℝ),
    (∀ j, 0 ≤ t j ∧ (t j)^(2*s) = Complex.normSq (z j)) ∧
    (∑ j, (t j)^r) < n ∧
    schurConditions (n-1) ((rootPoly z).derivative.comp (X+C (z i)))

/-- For a fixed degree and a positive rational exponent, the existence of
a counterexample is a finite system of real polynomial equalities and
strict or weak inequalities in the ordinary roots and their radii. -/
theorem degreeBound_iff_no_algebraicFailure {n r s : ℕ} (hn : 2 ≤ n)
    (hr : 0 < r) (hs : 0 < s) :
    DegreeBound n ((r:ℝ)/s) ↔ ¬ AlgebraicFailure n r s := by
  have hp : 0 < (r:ℝ)/s := div_pos (by exact_mod_cast hr) (by exact_mod_cast hs)
  have degree (z : Fin n → ℂ) (i : Fin n) :
      ((rootPoly z).derivative.comp (X+C (z i))).natDegree ≤ n-1 := by
    simp [natDegree_comp,natDegree_derivative,rootPoly]
  constructor
  · rintro h ⟨z,i,t,ht,hcost,hF⟩
    obtain ⟨w,hw,hbound⟩ := h z i 0
    have hcost' : (∑ j, ‖z j‖^((r:ℝ)/s)) < n := by
      simpa only [fun j => radial_power_lift _ _ (norm_nonneg _) (ht j).1 r s hs
        ((ht j).2.trans (Complex.normSq_eq_norm_sq _))] using hcost
    simp only [dist_zero_right] at hbound
    have hsmall := hbound.trans_lt ((div_lt_one (by exact_mod_cast i.pos : 0 < (n:ℝ))).2 hcost')
    have hd : dist (z i) w < 1 := by
      by_contra! hh
      exact (not_lt_of_ge (Real.one_le_rpow hh hp.le)) hsmall
    have hf := (schurConditions_iff _ (degree z i)).mp hF (w-z i)
      (by simpa [dist_comm,dist_eq_norm] using hd.le)
    apply hf
    simpa [eval_comp] using hw
  · intro h z i
    by_contra hbad
    have data := normalize_strict_counterexample hn hp z i hbad
    rcases data with ⟨y,a,c,_,_,_,hc,hf⟩
    let u := fun j => y j-c
    let t := fun j => ‖u j‖^((s:ℝ)⁻¹)
    have ht (j : Fin n) : 0 ≤ t j ∧ (t j)^(2*s) = Complex.normSq (u j) := by
      refine ⟨Real.rpow_nonneg (norm_nonneg _) _,?_⟩
      rw [Nat.mul_comm,pow_mul,← Real.rpow_natCast (t j) s]
      have e : (t j)^(s:ℝ) = ‖u j‖ := Real.rpow_inv_rpow (norm_nonneg _) (by exact_mod_cast hs.ne')
      rw [e,Complex.normSq_eq_norm_sq]
    apply h
    refine ⟨u,i,t,ht,?_,(schurConditions_iff _ (degree u i)).mpr ?_⟩
    · simpa only [fun j => radial_power_lift _ _ (norm_nonneg _) (ht j).1 r s hs
        ((ht j).2.trans (Complex.normSq_eq_norm_sq _)),u,← dist_eq_norm] using! hc
    · intro v hv hvroot
      simp only [eval_comp,eval_add,eval_X,eval_C] at hvroot
      have aff := derivative_eval_affine y 1 c (v+y i)
      simp only [one_mul,one_pow] at aff
      have he : v+y i-c = v+u i := by dsimp [u]; ring
      rw [he,hvroot] at aff
      have far := hf _ aff.symm
      have hd : dist (y i) (v+y i) = ‖v‖ := by rw [dist_comm,dist_eq_norm,add_sub_cancel_right]
      rw [hd] at far
      exact far.not_ge hv

end Borcea
