import Borcea.EndpointSectorPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real

namespace Borcea.EndpointSectorPolynomial

inductive Grade where
  | zero
  | pure (degree : ℕ)
  | mixed
  deriving DecidableEq

def Grade.sum : Grade → Grade → Grade
  | .zero, v | v, .zero => v
  | .pure n, .pure m => if n=m then .pure n else .mixed
  | _, _ => .mixed

def Grade.prod : Grade → Grade → Grade
  | .zero, _ | _, .zero => .zero
  | .pure n, .pure m => .pure (n+m)
  | _, _ => .mixed

def Grade.exp (g : Grade) (k : ℕ) : Grade :=
  if k=0 then .pure 0 else match g with
    | .zero => .zero
    | .pure n => .pure (n*k)
    | .mixed => .mixed

def Expr.grade : Expr → Grade
  | .C c => if c=0 then .zero else .pure 0
  | .T | .X | .Y => .pure 1
  | .add a b | .sub a b => a.grade.sum b.grade
  | .mul a b => a.grade.prod b.grade
  | .pow a k => a.grade.exp k

private def Grade.scales (r u v : ℝ) : Grade → Prop
  | .zero => u=0 ∧ v=0
  | .pure n => u=r^n*v
  | .mixed => True

private theorem scale_add {a b : Grade} {r u v s t : ℝ} (ha : a.scales r u v)
    (hb : b.scales r s t) : (a.sum b).scales r (u+s) (v+t) := by
  cases a <;> cases b
  case pure.pure n m => by_cases h : n=m <;> simp_all [Grade.sum,Grade.scales,mul_add]
  all_goals simp_all [Grade.sum,Grade.scales,mul_add]

private theorem scale_sub {a b : Grade} {r u v s t : ℝ} (ha : a.scales r u v)
    (hb : b.scales r s t) : (a.sum b).scales r (u-s) (v-t) := by
  cases a <;> cases b
  case pure.pure n m => by_cases h : n=m <;> simp_all [Grade.sum,Grade.scales,mul_sub]
  all_goals simp_all [Grade.sum,Grade.scales,mul_sub]

private theorem scale_mul {a b : Grade} {r u v s t : ℝ} (ha : a.scales r u v)
    (hb : b.scales r s t) : (a.prod b).scales r (u*s) (v*t) := by
  cases a <;> cases b <;> simp_all [Grade.prod,Grade.scales,pow_add] <;> ring

private theorem scale_pow {a : Grade} {r u v : ℝ} (ha : a.scales r u v) (k : ℕ) :
    (a.exp k).scales r (u^k) (v^k) := by
  by_cases hk : k=0
  · simp [hk,Grade.exp,Grade.scales]
  · cases a <;> simp_all [Grade.exp,Grade.scales,mul_pow,pow_mul,zero_pow]

private theorem Expr.scale_spec (e : Expr) (r t x y : ℝ) :
    e.grade.scales r (e.eval (r*t) (r*x) (r*y)) (e.eval t x y) := by
  induction e with
  | C c => by_cases hc : c=0 <;> simp [grade,eval,hc,Grade.scales]
  | T | X | Y => simp [grade,Grade.scales,eval]
  | add a b ha hb => exact scale_add ha hb
  | sub a b ha hb => exact scale_sub ha hb
  | mul a b ha hb => exact scale_mul ha hb
  | pow a k ha => exact scale_pow ha k

private theorem Expr.continuous_first (e : Expr) (x y : ℝ) : Continuous (fun t => e.eval t x y) := by
  induction e <;> simp only [eval] <;> fun_prop

theorem Expr.nonneg_of_plane (e : Expr) {d : ℕ} (hg : e.grade = .pure d)
    (plane : ∀ x y : ℝ, 0≤x → 0≤y → 0≤e.eval 1 x y)
    {t x y : ℝ} (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) : 0≤e.eval t x y := by
  have pos (r : ℝ) (hr : 0<r) : 0≤e.eval r x y := by
    have hs := e.scale_spec r 1 (x/r) (y/r)
    rw [hg] at hs
    change _ = r^d * _ at hs
    simpa [hr.ne',mul_div_cancel₀] using hs.ge.trans'
      (mul_nonneg (pow_nonneg hr.le d) (plane (x/r) (y/r) (div_nonneg hx hr.le) (div_nonneg hy hr.le)))
  have hclosed : IsClosed {r : ℝ | 0≤e.eval r x y} := isClosed_le continuous_const (e.continuous_first x y)
  exact (closure_minimal (s:=Set.Ioi 0) (t:={r : ℝ | 0≤e.eval r x y}) (fun r hr => pos r hr) hclosed)
    (by simpa only [closure_Ioi,Set.mem_Ici] using ht)

end Borcea.EndpointSectorPolynomial
