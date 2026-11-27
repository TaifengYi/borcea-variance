import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace Borcea.EndpointPacked
open Polynomial

/-- A value in a sufficiently large base determines a polynomial with
nonnegative integer coefficients. The value at one bounds every digit. -/
theorem eq_of_eval_base {p q : ℕ[X]} {b : ℕ} (hb : 1 < b)
    (hp : p.eval 1 < b) (hq : q.eval 1 < b) (he : p.eval b = q.eval b) : p=q := by
  suffices ∀ (d : ℕ) (f g : ℕ[X]), f.natDegree≤d → g.natDegree≤d →
      f.eval 1 < b → g.eval 1 < b → f.eval b = g.eval b → f=g by
    exact this (max p.natDegree q.natDegree) p q (le_max_left _ _) (le_max_right _ _) hp hq he
  intro d
  induction d with
  | zero =>
    intro f g hf hg _ _ h
    have h₁ := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
    have h₂ := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hg)
    have e₁ : f.eval b = f.coeff 0 := (congrArg (eval b) h₁).trans eval_C
    have e₂ : g.eval b = g.coeff 0 := (congrArg (eval b) h₂).trans eval_C
    exact h₁.trans ((congrArg C (e₁.symm.trans (h.trans e₂))).trans h₂.symm)
  | succ d ih =>
    intro f g hf hg hf1 hg1 h
    have hd (r : ℕ[X]) (a : ℕ) : r.divX.eval a*a+r.coeff 0 = r.eval a := by
      simpa only [eval_add,eval_mul,eval_X,eval_C] using congrArg (eval a) r.divX_mul_X_add
    have hf0 := hd f 1
    have hg0 := hd g 1
    simp only [mul_one] at hf0 hg0
    have hfsmall : f.coeff 0 < b := by omega
    have hgsmall : g.coeff 0 < b := by omega
    have hsum := (hd f b).trans (h.trans (hd g b).symm)
    have hc := congrArg (· % b) hsum
    simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hfsmall,Nat.mod_eq_of_lt hgsmall] at hc
    have hdiv : f.divX.eval b = g.divX.eval b := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0<b)
      omega
    have hpoly := ih f.divX g.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) (by omega) (by omega) hdiv
    rw [←f.divX_mul_X_add,←g.divX_mul_X_add,hpoly,hc]

end Borcea.EndpointPacked
