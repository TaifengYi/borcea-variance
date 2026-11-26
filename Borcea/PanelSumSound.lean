import Borcea.PanelSum
import Borcea.SmallFiniteGridCheck

namespace Borcea.PanelSum
open LowDegreeCover FiniteExclusions.Panel.Fixed

def Coefficients.physical (g : Coefficients) : SmallGrid.Coefficients :=
  ⟨g.quadraticLinear,g.quadraticSquare,g.linear,g.distance,g.betaWeight,g.linearWeight,g.retainedWeight⟩

def Profile.physical : Profile → FiniteExclusions.Panel.Fixed.Profile
  | .beta => .beta | .linear => .linear | .retainedBeta => .retainedBeta | .retainedLinear => .retainedLinear

private theorem pick_eq (i : Nat) : (pick i).physical = FiniteExclusions.Panel.Fixed.pick i := by
  rcases i with _|_|_|i <;> rfl

private theorem base_eq (f : Profile) (m : Nat) (g : Coefficients) (j i : Nat) :
    SmallGrid.base f.physical m g.physical j i = base f m g j i := by cases f <;> rfl

private theorem pow_eq (S a fuel n : Nat) : FiniteExclusions.Panel.Fixed.powNum S a fuel n = powNum S a fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ k ih => simp only [FiniteExclusions.Panel.Fixed.powNum,powNum,ih,FiniteExclusions.Panel.Fixed.mulUp,mulUp]

private theorem power_eq (f : Profile) (x n : Nat) : SmallGrid.power f.physical x n = power f x n := by
  cases f <;> simp only [Profile.physical,SmallGrid.power,power,pow_eq] <;> rfl

private theorem panel_eq (f : Profile) (g : Coefficients) (m j : Nat) :
    SmallGrid.panel f.physical g.physical m j = panel f g m j := by
  unfold SmallGrid.panel panel
  rw [base_eq,base_eq,power_eq,power_eq]
  cases f <;> rfl

private theorem sum_eq (f : Nat → Nat) (n : Nat) : FiniteExclusions.Panel.Fixed.sumNum f n = sumNum f n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [FiniteExclusions.Panel.Fixed.sumNum,sumNum,ih]

theorem integral_eq (g : Coefficients) (m N mask : Nat) :
    SmallGrid.integral g.physical m N mask = val (denominator N) (total g m N mask) := by
  unfold SmallGrid.integral total
  rw [sum_eq]
  apply congrArg (val (denominator N))
  apply congrArg (fun f => sumNum f N)
  funext j
  rw [←pick_eq,panel_eq]

/-- A certificate produced in an Init-only module supplies an upper integral
bound to the full small-degree or centroid proof without reevaluating its mesh. -/
theorem Record.integral_le (r : Record) (ok : r.check = true) :
    SmallGrid.integral r.coefficients.physical r.degreeIndex r.panels r.mask ≤
      val (denominator r.panels) r.bound := by
  rw [integral_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true ok) (Nat.cast_nonneg _)

end Borcea.PanelSum
