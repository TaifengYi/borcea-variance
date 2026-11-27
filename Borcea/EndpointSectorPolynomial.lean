import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Borcea.EndpointSectorPolynomial

inductive Expr where
  | C (z : ℤ)
  | T | X | Y
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | pow (base : Expr) (k : ℕ)
  deriving Inhabited

def Expr.eval (e : Expr) (t x y : ℝ) : ℝ :=
  match e with
  | .C z => z
  | .T => t
  | .X => x
  | .Y => y
  | .add a b => a.eval t x y + b.eval t x y
  | .sub a b => a.eval t x y - b.eval t x y
  | .mul a b => a.eval t x y * b.eval t x y
  | .pow a k => (a.eval t x y)^k

private abbrev Powers := ℕ × ℕ × ℕ
private abbrev Term := Powers × ℤ
private abbrev Poly := List Term

private def weight (u : Powers) (t x y : ℝ) : ℝ := t^u.1*x^u.2.1*y^u.2.2
private def termVal (p : Term) (t x y : ℝ) : ℝ := (p.2:ℝ)*weight p.1 t x y
private def value (p : Poly) (t x y : ℝ) : ℝ := (p.map fun u => termVal u t x y).sum

private theorem value_cons (u : Term) (p : Poly) (t x y : ℝ) :
    value (u::p) t x y = termVal u t x y + value p t x y := rfl

/-- Merge the head of the first ordered row into a second ordered row. -/
private def mergeHead (a : Term) (as : Poly) (tail : Poly → Poly) : Poly → Poly
  | [] => a::as
  | b::bs =>
    if a.1 = b.1 then
      let c := a.2+b.2
      if c = 0 then tail bs else (a.1,c)::tail bs
    else if a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2.1 < b.1.2.1 ||
        (a.1.2.1 == b.1.2.1 && a.1.2.2 < b.1.2.2))) then a::tail (b::bs)
    else b::mergeHead a as tail bs

private def plus : Poly → Poly → Poly
  | [], q => q
  | a::p, q => mergeHead a p (plus p) q

private theorem mergeHead_value (a : Term) (p : Poly) (tail : Poly → Poly) (t x y : ℝ)
    (ih : ∀ q, value (tail q) t x y = value p t x y + value q t x y) (q : Poly) :
    value (mergeHead a p tail q) t x y = termVal a t x y + value p t x y + value q t x y := by
  induction q with
  | nil => simp [mergeHead,value,termVal]
  | cons b q h =>
    rw [mergeHead]
    split
    next he =>
      dsimp only
      split
      next hz =>
        rw [ih,value_cons]
        have hcast : (a.2:ℝ)+(b.2:ℝ)=0 := by exact_mod_cast hz
        dsimp [termVal]; rw [he]
        linear_combination -(weight b.1 t x y)*hcast
      next =>
        rw [value_cons,ih,value_cons]; simp only [termVal,Int.cast_add,he]; ring
    next =>
      split
      · rw [value_cons,ih]; ring
      · rw [value_cons,h,value_cons]; ring

private theorem plus_value (p q : Poly) (t x y : ℝ) :
    value (plus p q) t x y = value p t x y + value q t x y := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih => exact mergeHead_value a p (plus p) t x y ih q

private def neg (p : Poly) := p.map fun a => (a.1,-a.2)

private theorem neg_value (p : Poly) (t x y : ℝ) :
    value (neg p) t x y = -value p t x y := by
  induction p with
  | nil => simp [neg,value]
  | cons a p ih =>
    change termVal (a.1,-a.2) t x y + value (neg p) t x y = -(termVal a t x y + value p t x y)
    rw [ih]; simp only [termVal,Int.cast_neg]; ring

private def timesTerm (a b : Term) : Term :=
  ((a.1.1+b.1.1,a.1.2.1+b.1.2.1,a.1.2.2+b.1.2.2),a.2*b.2)

private theorem timesTerm_value (a b : Term) (t x y : ℝ) :
    termVal (timesTerm a b) t x y = termVal a t x y * termVal b t x y := by
  simp [timesTerm,termVal,weight,pow_add]; ring

private theorem row_value (a : Term) (p : Poly) (t x y : ℝ) :
    value (p.map (timesTerm a)) t x y = termVal a t x y*value p t x y := by
  induction p with
  | nil => simp [value]
  | cons b p ih => rw [List.map_cons,value_cons,value_cons,timesTerm_value,ih,mul_add]

private def times : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => plus (q.map (timesTerm a)) (times p q)

private theorem times_value (p q : Poly) (t x y : ℝ) :
    value (times p q) t x y = value p t x y * value q t x y := by
  induction p with
  | nil => simp [times,value]
  | cons a p ih => rw [times,plus_value,row_value,ih,value_cons,add_mul]

private def constant (z : ℤ) : Poly := if z = 0 then [] else [((0,0,0),z)]

private theorem constant_value (z : ℤ) (t x y : ℝ) :
    value (constant z) t x y = z := by
  by_cases hz : z = 0 <;> simp [constant,hz,value,termVal,weight]

private def power (p : Poly) : ℕ → Poly
  | 0 => constant 1
  | k+1 => times p (power p k)

private theorem power_value (p : Poly) (k : ℕ) (t x y : ℝ) :
    value (power p k) t x y = (value p t x y)^k := by
  induction k with
  | zero => simp [power,constant_value]
  | succ k ih => rw [power,times_value,ih,pow_succ']

private def compile : Expr → Poly
  | .C z => constant z
  | .T => [((1,0,0),1)]
  | .X => [((0,1,0),1)]
  | .Y => [((0,0,1),1)]
  | .add a b => plus (compile a) (compile b)
  | .sub a b => plus (compile a) (neg (compile b))
  | .mul a b => times (compile a) (compile b)
  | .pow a k => power (compile a) k

private theorem compile_value (e : Expr) (t x y : ℝ) :
    value (compile e) t x y = e.eval t x y := by
  induction e with
  | C z => exact constant_value z t x y
  | T | X | Y => simp [compile,Expr.eval,value,termVal,weight]
  | add a b ha hb => rw [compile,plus_value,ha,hb,Expr.eval]
  | sub a b ha hb => rw [compile,plus_value,neg_value,ha,hb,Expr.eval,sub_eq_add_neg]
  | mul a b ha hb => rw [compile,times_value,ha,hb,Expr.eval]
  | pow a k ha => rw [compile,power_value,ha,Expr.eval]

/-- Integer coefficient test after expanding and collecting equal monomials. -/
def Expr.valid (e : Expr) : Bool := (compile e).all fun a => decide (0 ≤ a.2)

/-- An explicit coefficient table allows a subdivision to reuse a polynomial
expansion already checked at its parent. -/
def Expr.ofTable (p : List ((ℕ × ℕ × ℕ) × ℤ)) : Expr :=
  p.foldr (fun (a,b) e => .add (.mul (.C b)
    (.mul (.mul (.pow .T a.1) (.pow .X a.2.1)) (.pow .Y a.2.2))) e) (.C 0)

def Expr.hasTable (e : Expr) (p : List ((ℕ × ℕ × ℕ) × ℤ)) : Bool :=
  decide (compile e = p)

theorem Expr.eval_ofTable (e : Expr) (p : List ((ℕ × ℕ × ℕ) × ℤ))
    (h : e.hasTable p = true) (t x y : ℝ) : e.eval t x y = (Expr.ofTable p).eval t x y := by
  have he : compile e = p := of_decide_eq_true h
  rw [←compile_value,he]
  clear he h
  induction p with
  | nil => simp [value,Expr.ofTable,Expr.eval]
  | cons a p ih =>
    change termVal a t x y + value p t x y = _ 
    rw [ih]
    rfl

theorem Expr.nonneg_of_valid (e : Expr) (h : e.valid = true) {t x y : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ e.eval t x y := by
  rw [← compile_value]
  have hc := List.all_eq_true.mp h
  apply List.sum_nonneg
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  have hcoef : (0:ℤ) ≤ a.2 := of_decide_eq_true (hc a ha)
  dsimp [termVal,weight]
  positivity

end Borcea.EndpointSectorPolynomial
