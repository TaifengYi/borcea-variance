import Borcea.EndpointSectorPacked

namespace Borcea.EndpointSectorPolynomial
open Polynomial

/-- Degree bound in the last coordinate, used to recover bivariate coefficients. -/
def Expr.yDegree : Expr → ℕ
  | .C _ | .T | .X => 0
  | .Y => 1
  | .add a b | .sub a b => max a.yDegree b.yDegree
  | .mul a b => a.yDegree+b.yDegree
  | .pow a k => a.yDegree*k

private theorem mass_bound (e : Expr) (y : ℕ) (hy : 1≤y) :
    e.mass 1 1 y ≤ e.mass 1 1 1 * y^e.yDegree := by
  induction e with
  | C z => simp [Expr.mass,Expr.yDegree]
  | T | X | Y => simp [Expr.mass,Expr.yDegree]
  | add a b ha hb | sub a b ha hb =>
    simp only [Expr.mass,Expr.yDegree,add_mul]
    apply Nat.add_le_add
    · exact ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (le_max_left _ _)))
    · exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (le_max_right _ _)))
  | mul a b ha hb =>
    simp only [Expr.mass,Expr.yDegree,pow_add]
    exact (Nat.mul_le_mul ha hb).trans_eq (by ac_rfl)
  | pow a k ha =>
    simp only [Expr.mass,Expr.yDegree,pow_mul] at *
    simpa only [mul_pow] using Nat.pow_le_pow_left ha k

private theorem real_poly_tail {p q : ℝ[X]} (N : ℕ)
    (h : ∀ n : ℕ, p.eval ((n+N:ℕ):ℝ) = q.eval ((n+N:ℕ):ℝ)) : p=q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun n : ℕ => ((n+N:ℕ):ℝ)) := by
    intro i j hij
    change ((i+N:ℕ):ℝ) = ((j+N:ℕ):ℝ) at hij
    have h' : i+N=j+N := by exact_mod_cast hij
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  exact h n

/-- A single exact integer equality certifies the identity of two bivariate
polynomials. The two base expansions are injective under the stated bounds. -/
theorem packed_plane (e f : Expr) (b d : ℕ) (hb : 1<b)
    (hm : e.mass 1 1 1 + f.mass 1 1 1 < b)
    (hd : e.yDegree ≤ d ∧ f.yDegree ≤ d)
    (he : e.rval (1:ℤ) ((b^(d+1):ℕ):ℤ) (b:ℤ) = f.rval 1 ((b^(d+1):ℕ):ℤ) (b:ℤ))
    (x y : ℝ) : e.eval 1 x y = f.eval 1 x y := by
  have along (k : ℕ) :
      e.rval (1:ℤ) ((k^(d+1):ℕ):ℤ) (k:ℤ)=f.rval 1 ((k^(d+1):ℕ):ℤ) (k:ℤ) := by
    simpa using packed_curve e f (C 1) (Polynomial.X^(d+1)) Polynomial.X hb (by simpa using hm)
      (by simpa using he) k
  have natplane (j k : ℕ) (hk : b≤k) :
      e.rval (1:ℤ) (j:ℤ) (k:ℤ)=f.rval 1 (j:ℤ) (k:ℤ) := by
    have hk' : 1<k := lt_of_lt_of_le hb hk
    have bound (a : Expr) (ha : a.yDegree≤d) :
        a.mass 1 1 k ≤ a.mass 1 1 1 * k^d :=
      (mass_bound a k hk'.le).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk'.le ha))
    have hm' : e.mass 1 1 k + f.mass 1 1 k < k^(d+1) := by
      refine (Nat.add_le_add (bound e hd.1) (bound f hd.2)).trans_lt ?_
      rw [←add_mul,pow_succ,mul_comm (k^d)]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hm hk) (by positivity)
    have hb' : 1<k^(d+1) := one_lt_pow₀ hk' (by omega)
    simpa using packed_curve e f (C 1) Polynomial.X (C k) hb' (by simpa using hm')
      (by simpa using along k) j
  have realnat (j k : ℕ) (hk : b≤k) :
      e.rval (1:ℝ) (j:ℝ) (k:ℝ)=f.rval 1 (j:ℝ) (k:ℝ) := by
    simpa only [Expr.rval_map,map_one,map_natCast] using
      congrArg (Int.castRingHom ℝ) (natplane j k hk)
  have along_y (j : ℕ) (v : ℝ) : e.rval (1:ℝ) (j:ℝ) v = f.rval 1 (j:ℝ) v := by
    let p (a : Expr) := a.rval (1:ℝ[X]) (C (j:ℝ)) Polynomial.X
    have ev (a : Expr) (r : ℝ) : (p a).eval r = a.rval 1 (j:ℝ) r := by
      simpa [p] using Expr.rval_map (evalRingHom r) a (1:ℝ[X]) (C (j:ℝ)) Polynomial.X
    have h := real_poly_tail (p:=p e) (q:=p f) b fun k => by
      rw [ev,ev]; exact realnat j (k+b) (by omega)
    rw [←ev,←ev,h]
  let p (a : Expr) := a.rval (1:ℝ[X]) Polynomial.X (C y)
  have ev (a : Expr) (r : ℝ) : (p a).eval r = a.rval 1 r y := by
    simpa [p] using Expr.rval_map (evalRingHom r) a (1:ℝ[X]) Polynomial.X (C y)
  have h := real_poly_tail (p:=p e) (q:=p f) 0 fun k => by
    rw [ev,ev]; exact along_y (k+0) y
  rw [←Expr.rval_real,←Expr.rval_real,←ev,←ev,h]

end Borcea.EndpointSectorPolynomial
