import Borcea.FiniteCells
import Mathlib.Tactic.NormNum

namespace Borcea.FiniteCells

/-- Each triple provides a radius ceiling, reciprocal second-moment ceiling
and rational bound on the mean of the absolute primitive factors. -/
structure DirectRectangle where
  a : ℚ
  s : ℚ
  k : ℚ
  deriving DecidableEq

def directRectangles : List DirectRectangle :=
  [⟨5,6/16,188/256⟩,⟨1041/256,7/16,198/256⟩,⟨835/256,8/16,206/256⟩,
   ⟨657/256,9/16,214/256⟩,⟨515/256,10/16,221/256⟩,⟨387/256,11/16,228/256⟩,
   ⟨286/256,12/16,234/256⟩,⟨193/256,13/16,240/256⟩,⟨107/256,14/16,246/256⟩,
   ⟨39/256,15/16,251/256⟩]

def DirectRectangle.Valid (t : DirectRectangle) : Prop :=
  t.s ≤ 1 ∧ 0 ≤ t.k ∧ t.s^6 ≤ t.k^19 ∧ 0 < 1-t.k-t.k/146 ∧
    t.k^147+t.s^73+t.a^2*t.s/(148*(1-t.k-t.k/146)^2) < 1

instance (t : DirectRectangle) : Decidable t.Valid := by unfold DirectRectangle.Valid; infer_instance

private theorem all_rectangles_valid : directRectangles.all (fun t => decide t.Valid) := by
  decide +kernel

theorem rectangle_valid (t : DirectRectangle) (h : t ∈ directRectangles) : t.Valid :=
  of_decide_eq_true (List.all_eq_true.mp all_rectangles_valid t h)

def directReject (c : Cell) : Bool :=
  directRectangles.any (fun t => decide (c.a.hi ≤ t.a ∧ c.s.hi ≤ t.s))

theorem directReject_sound {a r s m : ℝ} (c : Cell) (h : c.Contains a r s m)
    (H : ∀ t ∈ directRectangles, a ≤ (t.a:ℝ) → s ≤ (t.s:ℝ) → False) :
    directReject c = false := by
  cases hb : directReject c with
  | false => rfl
  | true =>
    obtain ⟨t,ht,hb⟩ := List.any_eq_true.mp hb
    have hc := of_decide_eq_true hb
    exact (H t ht (h.1.2.trans (by exact_mod_cast hc.1))
      (h.2.2.1.2.trans (by exact_mod_cast hc.2))).elim

end Borcea.FiniteCells
