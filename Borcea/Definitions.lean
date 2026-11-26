import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Definitions adapted from the supplied `Borcea_Lean/statements/Targets.lean`.
The tuple lists every complex zero with its multiplicity. -/

namespace Borcea

noncomputable def rootPoly {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (z i))

def MarkedBound {n : ℕ} (p : ℝ) (z : Fin n → ℂ) (i : Fin n) : Prop :=
  ∀ c : ℂ, ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧
    dist (z i) w ^ p ≤ (∑ j, dist (z j) c ^ p) / (n : ℝ)

def DegreeBound (n : ℕ) (p : ℝ) : Prop :=
  ∀ (z : Fin n → ℂ) (i : Fin n), MarkedBound p z i

def AllDegreeUpperRange : Prop :=
  ∀ (n : ℕ) (p : ℝ), 2 ≤ n → (33 : ℝ) / 20 ≤ p → DegreeBound n p

def LargeDegreeEndpoint : Prop := ∀ n : ℕ, 149 ≤ n → DegreeBound n 1

def LargeDegreeRange : Prop :=
  ∀ (n : ℕ) (p : ℝ), 149 ≤ n → 1 ≤ p → DegreeBound n p

end Borcea
