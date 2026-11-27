import Borcea.EndpointSectorPolynomial
import Borcea.EndpointPackedPolynomial

namespace Borcea.EndpointSectorPolynomial
open Polynomial

def Expr.rval {R : Type*} [Ring R] (e : Expr) (t x y : R) : R :=
  match e with
  | .C z => z
  | .T => t
  | .X => x
  | .Y => y
  | .add a b => a.rval t x y + b.rval t x y
  | .sub a b => a.rval t x y - b.rval t x y
  | .mul a b => a.rval t x y * b.rval t x y
  | .pow a n => (a.rval t x y)^n

theorem Expr.rval_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (e : Expr)
    (t x y : R) : f (e.rval t x y) = e.rval (f t) (f x) (f y) := by
  induction e <;> simp_all [rval]

theorem Expr.rval_real (e : Expr) (t x y : ℝ) : e.rval t x y=e.eval t x y := by
  induction e <;> simp_all [rval,eval]

def Expr.mass (e : Expr) (t x y : ℕ) : ℕ :=
  match e with
  | .C z => z.natAbs
  | .T => t
  | .X => x
  | .Y => y
  | .add a b | .sub a b => a.mass t x y + b.mass t x y
  | .mul a b => a.mass t x y * b.mass t x y
  | .pow a n => (a.mass t x y)^n

theorem Expr.mass_mono (e : Expr) {t x y T X Y : ℕ} (ht : t≤T) (hx : x≤X) (hy : y≤Y) :
    e.mass t x y ≤ e.mass T X Y := by
  induction e with
  | C => exact le_rfl
  | T => exact ht
  | X => exact hx
  | Y => exact hy
  | add a b ha hb | sub a b ha hb => exact Nat.add_le_add ha hb
  | mul a b ha hb => exact Nat.mul_le_mul ha hb
  | pow a n ha => exact Nat.pow_le_pow_left ha n

private def pairMul {R : Type*} [Semiring R] (p q : R × R) : R × R :=
  (p.1*q.1+p.2*q.2, p.1*q.2+p.2*q.1)

private def pairPow {R : Type*} [Semiring R] (p : R × R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => pairMul (pairPow p n) p

private def pairVal {R : Type*} [Semiring R] (e : Expr) (t x y : R) : R × R :=
  match e with
  | .C z => ((z.toNat : R),((-z).toNat : R))
  | .T => (t,0)
  | .X => (x,0)
  | .Y => (y,0)
  | .add a b => let p := pairVal a t x y; let q := pairVal b t x y; (p.1+q.1,p.2+q.2)
  | .sub a b => let p := pairVal a t x y; let q := pairVal b t x y; (p.1+q.2,p.2+q.1)
  | .mul a b => pairMul (pairVal a t x y) (pairVal b t x y)
  | .pow a n => pairPow (pairVal a t x y) n

private def pairMap {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : R×R) : S×S :=
  (f p.1,f p.2)

private theorem map_pairPow {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : R × R)
    (n : ℕ) : pairMap f (pairPow p n) = pairPow (pairMap f p) n := by
  induction n with
  | zero => simp [pairPow,pairMap]
  | succ n ih =>
    rw [pairPow,pairPow,←ih]
    simp [pairMap,pairMul]

private theorem map_pairVal {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (e : Expr)
    (t x y : R) : pairMap f (pairVal e t x y)=pairVal e (f t) (f x) (f y) := by
  induction e <;> simp only [pairVal]
  case pow a n h => rw [map_pairPow,h]
  all_goals simp_all [pairMap,pairMul,Prod.ext_iff]

private theorem mass_pairPow (p : ℕ × ℕ) (n : ℕ) :
    (pairPow p n).1+(pairPow p n).2=(p.1+p.2)^n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih => rw [pow_succ,←ih]; simp only [pairPow,pairMul]; ring

private theorem mass_pairVal (e : Expr) (t x y : ℕ) :
    (pairVal e t x y).1+(pairVal e t x y).2=e.mass t x y := by
  induction e with
  | C z => cases z <;> simp [pairVal,Expr.mass]
  | T | X | Y => simp [pairVal,Expr.mass]
  | pow a n ih => simp only [pairVal,Expr.mass,mass_pairPow,ih]
  | add a b ih₁ ih₂ | sub a b ih₁ ih₂ | mul a b ih₁ ih₂ =>
    simp only [pairVal,Expr.mass,pairMul,←ih₁,←ih₂]; ring

private def diff (p : ℕ × ℕ) : ℤ := (p.1:ℤ)-(p.2:ℤ)

private theorem diff_pairPow (p : ℕ × ℕ) (n : ℕ) :
    diff (pairPow p n)=(diff p)^n := by
  induction n with
  | zero => simp [pairPow,diff]
  | succ n ih => rw [pow_succ,←ih]; simp [pairPow,pairMul,diff]; ring

private theorem diff_pairVal (e : Expr) (t x y : ℕ) :
    diff (pairVal e t x y)=e.rval (t:ℤ) (x:ℤ) (y:ℤ) := by
  induction e with
  | C z => cases z <;> simp [pairVal,Expr.rval,diff]
  | T | X | Y => simp [pairVal,Expr.rval,diff]
  | pow a n ih => simp only [pairVal,Expr.rval,diff_pairPow,ih]
  | add a b ih₁ ih₂ | sub a b ih₁ ih₂ | mul a b ih₁ ih₂ =>
    simp only [pairVal,Expr.rval,←ih₁,←ih₂,pairMul,diff,Nat.cast_add,Nat.cast_mul]; ring

/-- An integer equality at the large base certifies identity on a whole
polynomial curve. The mass bound keeps each natural coefficient below the base. -/
theorem packed_curve (e f : Expr) (T X Y : ℕ[X]) {b : ℕ} (hb : 1<b)
    (hm : e.mass (T.eval 1) (X.eval 1) (Y.eval 1) + f.mass (T.eval 1) (X.eval 1) (Y.eval 1) < b)
    (he : e.rval ((T.eval b : ℕ) : ℤ) ((X.eval b : ℕ) : ℤ) ((Y.eval b : ℕ) : ℤ)=
      f.rval ((T.eval b : ℕ) : ℤ) ((X.eval b : ℕ) : ℤ) ((Y.eval b : ℕ) : ℤ)) (k : ℕ) :
    e.rval ((T.eval k : ℕ) : ℤ) ((X.eval k : ℕ) : ℤ) ((Y.eval k : ℕ) : ℤ)=
      f.rval ((T.eval k : ℕ) : ℤ) ((X.eval k : ℕ) : ℤ) ((Y.eval k : ℕ) : ℤ) := by
  let p := pairVal e T X Y
  let q := pairVal f T X Y
  have vals (a : ℕ) (v : Expr) :
      (((pairVal v T X Y).1.eval a), ((pairVal v T X Y).2.eval a)) =
        pairVal v (T.eval a) (X.eval a) (Y.eval a) := map_pairVal (evalRingHom a) v T X Y
  have mass (v : Expr) :
      (pairVal v T X Y).1.eval 1 + (pairVal v T X Y).2.eval 1 = v.mass (T.eval 1) (X.eval 1) (Y.eval 1) := by
    simpa only using (congrArg (fun v : ℕ×ℕ => v.1+v.2) (vals 1 v)).trans (mass_pairVal v _ _ _)
  have h₁ := mass e
  have h₂ := mass f
  have hd (a : ℕ) (v : Expr) :
      (((pairVal v T X Y).1.eval a : ℕ) : ℤ) - (((pairVal v T X Y).2.eval a : ℕ) : ℤ) =
        v.rval ((T.eval a : ℕ) : ℤ) ((X.eval a : ℕ) : ℤ) ((Y.eval a : ℕ) : ℤ) :=
    (congrArg diff (vals a v)).trans (diff_pairVal v _ _ _)
  have hpoly : p.1+q.2 = q.1+p.2 := by
    apply Borcea.EndpointPacked.eq_of_eval_base hb
    · simp only [p,q,eval_add]; omega
    · simp only [p,q,eval_add]; omega
    · simp only [p,q,eval_add]; have h₃ := hd b e; have h₄ := hd b f; omega
  have h := congrArg (eval k) hpoly
  simp only [p,q,eval_add] at h
  have h₃ := hd k e
  have h₄ := hd k f
  omega

end Borcea.EndpointSectorPolynomial
