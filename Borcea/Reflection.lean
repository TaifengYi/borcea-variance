import Borcea.Definitions
import BorceaVariance.ReciprocalAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Borcea
open scoped ComplexConjugate

theorem rootPoly_conj {n : ℕ} (z : Fin n → ℂ) :
    rootPoly (fun j => conj (z j)) = (rootPoly z).map (starRingEnd ℂ) := by
  simp [rootPoly, Polynomial.map_prod]

/-- Reflection preserves the critical multiset, including all multiplicities. -/
theorem critical_roots_conj {n : ℕ} (z : Fin n → ℂ) :
    (rootPoly (fun j => conj (z j))).derivative.roots =
      (rootPoly z).derivative.roots.map (starRingEnd ℂ) := by
  rw [rootPoly_conj, Polynomial.derivative_map]
  exact (IsAlgClosed.splits _).roots_map_of_injective (starRingEnd ℂ).injective

/-- Reflection preserves the marked critical-distance inequality with an
arbitrary real exponent and acts on every possible trial center. -/
theorem markedBound_conj_iff {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (p : ℝ) :
    MarkedBound p (fun j => conj (z j)) i ↔ MarkedBound p z i := by
  have forward (x : Fin n → ℂ) (h : MarkedBound p x i) : MarkedBound p (fun j => conj (x j)) i := by
    intro c
    obtain ⟨w,hw,hd⟩ := h (conj c)
    refine ⟨conj w, ?_, ?_⟩
    · rw [rootPoly_conj, Polynomial.derivative_map, Polynomial.eval_map_apply,hw,map_zero]
    · simpa only [Complex.dist_conj_conj,Complex.dist_conj_comm,Complex.conj_conj] using hd
  constructor
  · intro h
    simpa only [Complex.conj_conj] using forward _ h
  · exact forward z

open BorceaVariance

/-- The normalized real mark and the three scalar coordinates of the
ordinary-root certificate are fixed by simultaneous complex conjugation. -/
theorem certificate_coordinates_conj {n m : ℕ} (z : Fin n → ℂ) (a : ℝ) (ζ : Fin m → ℂ) :
    let q := reciprocalFamily a ζ
    let z' := fun j => conj (z j)
    let q' := reciprocalFamily a (fun j => conj (ζ j))
    (a, ‖mean q'‖, secondMoment q', ‖(rootPoly z').eval 0‖) =
      (a, ‖mean q‖, secondMoment q, ‖(rootPoly z).eval 0‖) := by
  let q := reciprocalFamily a ζ
  let q' := reciprocalFamily a (fun j => conj (ζ j))
  have hq (j : Fin m) : q' j = conj (q j) := by simp [q,q',reciprocalFamily]
  have hmean : mean q' = conj (mean q) := by
    apply Complex.ext <;> simp [BorceaVariance.mean,QuadraticTangZhang.meanComplex,
      QuadraticTangZhang.meanRe,QuadraticTangZhang.meanIm,hq,Finset.sum_neg_distrib,neg_div]
  have hs : secondMoment q' = secondMoment q := by
    simp [BorceaVariance.secondMoment,QuadraticTangZhang.secondMoment,hq,Complex.normSq_eq_norm_sq]
  have he : (rootPoly (fun j => conj (z j))).eval 0 = conj ((rootPoly z).eval 0) := by
    rw [rootPoly_conj, ← Polynomial.eval_map_apply]
    simp
  change (a, ‖mean q'‖, secondMoment q', _) = (a, ‖mean q‖, secondMoment q, _)
  rw [hmean,hs,he,Complex.norm_conj,Complex.norm_conj]

end Borcea
