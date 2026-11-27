import Borcea.QuarticIntervals
import Mathlib.Tactic

namespace Borcea.GaussianCubic
open FiniteCells QuarticEndpoint

inductive Form
  | const (q : ℚ)
  | x | y
  | add (a b : Form) | sub (a b : Form) | mul (a b : Form) | sq (a : Form)
deriving Inhabited

def Form.val (x y : ℝ) : Form → ℝ
  | .const q => q | .x => x | .y => y
  | .add a b => val x y a+val x y b
  | .sub a b => val x y a-val x y b
  | .mul a b => val x y a*val x y b
  | .sq a => (val x y a)^2

def Form.box (X Y : Interval) : Form → Interval
  | .const q => I.pt q | .x => X | .y => Y
  | .add a b => I.add (box X Y a) (box X Y b)
  | .sub a b => I.sub (box X Y a) (box X Y b)
  | .mul a b => I.mul (box X Y a) (box X Y b)
  | .sq a => I.sq (box X Y a)

theorem Form.sound (e : Form) {X Y : Interval} {x y : ℝ} (hx : X.Contains x) (hy : Y.Contains y) :
    (e.box X Y).Contains (e.val x y) := by
  induction e with
  | const q => exact I.pt_mem q
  | x => exact hx
  | y => exact hy
  | add a b ha hb => exact I.add_mem ha hb
  | sub a b ha hb => exact I.sub_mem ha hb
  | mul a b ha hb => exact I.mul_mem ha hb
  | sq a ha => exact I.sq_mem ha

structure Row where
  g : ℚ
  h : ℚ
  K : ℚ
  B : ℚ
  D : ℚ
  E : ℚ

def form (r : Row) : Form :=
  let x2 := Form.sq .x
  let y2 := Form.sq .y
  let s (q : ℚ) := Form.mul (.const q)
  .add (.add (s (r.g*r.K-r.B) (.sq y2))
    (s (r.g*r.B+r.h*r.K-2*r.D) (.mul (.mul .x .y) y2)))
    (.add (s (r.g*r.D+r.h*r.B-3*r.E) (.mul x2 y2))
      (.add (s (r.g*r.E+r.h*r.D) (.mul (.mul .x .y) x2)) (s (r.h*r.E) (.sq x2))))

def rhs (r : Row) : Form :=
  let x2 := Form.sq .x
  let y2 := Form.sq .y
  .mul (.mul x2 y2) (.add (.sub (.mul (.const 9) (.sq y2))
    (.mul (.const (6*r.h)) (.mul x2 y2))) (.sq x2))

def accepts (r : Row) (X : Interval) : Bool :=
  let Y := I.sub (I.pt 1) X
  let lo := ((form r).box X Y).lo
  0≤lo && ((rhs r).box X Y).hi≤lo^2

def check (r : Row) : ℕ → Interval → Bool
  | 0,X => accepts r X
  | k+1,X => accepts r X || (check r k X.left && check r k X.right)

private theorem fromBox (r : Row) {X : Interval} {x : ℝ} (hx : X.Contains x) (ok : accepts r X=true) :
    0≤(form r).val x (1-x) ∧ (rhs r).val x (1-x)≤((form r).val x (1-x))^2 := by
  let Y := I.sub (I.pt 1) X
  have hy : Y.Contains (1-x) := I.sub_mem (by simpa using I.pt_mem 1) hx
  have hu := (rhs r).sound hx hy
  have hl := (form r).sound hx hy
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  have l0 : (0:ℝ)≤(((form r).box X Y).lo:ℝ) := by exact_mod_cast ok.1
  have sqb : (((rhs r).box X Y).hi:ℝ)≤(((form r).box X Y).lo:ℝ)^2 := by exact_mod_cast ok.2
  exact ⟨l0.trans hl.1,hu.2.trans (sqb.trans (pow_le_pow_left₀ l0 hl.1 2))⟩

theorem checked (r : Row) {k : ℕ} {X : Interval} {x : ℝ} (hx : X.Contains x)
    (ok : check r k X=true) : 0≤(form r).val x (1-x) ∧
    (rhs r).val x (1-x)≤((form r).val x (1-x))^2 := by
  induction k generalizing X with
  | zero => exact fromBox r hx ok
  | succ k ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with cut | sub
    · exact fromBox r hx cut
    rcases Interval.cover hx with l|h
    · exact ih l sub.1
    · exact ih h sub.2

theorem on_ray (r : Row) {k : ℕ} (ok : check r k ⟨0,1⟩=true) (t : ℝ) (ht : 0≤t) :
    let H := ((r.g:ℝ)+r.h*t)*(r.K+r.B*t+r.D*t^2+r.E*t^3)-(r.B+2*r.D*t+3*r.E*t^2)
    0≤H ∧ t^2*(9-6*(r.h:ℝ)*t^2+t^4)≤H^2 := by
  let H := ((r.g:ℝ)+r.h*t)*(r.K+r.B*t+r.D*t^2+r.E*t^3)-(r.B+2*r.D*t+3*r.E*t^2)
  let x := t/(1+t)
  let y := 1/(1+t)
  have pos : 0<1+t := by linarith only [ht]
  have yeq : 1-x=y := by dsimp [x,y];field_simp;ring
  have hx : (⟨0,1⟩ : Interval).Contains x := by
    constructor
    · simpa [x] using div_nonneg ht pos.le
    · simpa [x] using (div_le_one pos).mpr (show t≤1+t by linarith)
  obtain ⟨s,q⟩ := checked r hx ok
  rw [yeq] at s q
  have p : (form r).val x y=H/(1+t)^4 := by
    dsimp [form,Form.val,H,x,y];push_cast;field_simp <;> ring
  have v : (rhs r).val x y=t^2*(9-6*(r.h:ℝ)*t^2+t^4)/(1+t)^8 := by
    dsimp [rhs,Form.val,x,y];push_cast;field_simp <;> ring
  rw [p] at s
  rw [p,v,div_pow,←pow_mul] at q
  constructor
  · exact nonneg_of_mul_nonneg_left (show 0≤H * (1 / (1+t)^4) by simpa [div_eq_mul_inv] using s) (by positivity : 0 < 1 / (1+t)^4)
  · exact (div_le_div_iff_of_pos_right (pow_pos pos 8)).mp q

end Borcea.GaussianCubic
