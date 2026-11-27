import Borcea.EndpointInnerRatioGrid

namespace Borcea.InnerRatioGrid
open FiniteCells

inductive Cover where
  | leaf
  | ratio (left right : Cover)
  | mass (left right : Cover)
  | threshold (left right : Cover)

def allowance (b : Row) : ℚ := 97/100 -
  (if 300≤b.mass.lo then 1/100 else b.radius.hi+3/1000)

def splitMass (b : Row) (t : ℚ) : Row × Row :=
  ({b with mass:=⟨b.mass.lo,t⟩},{b with mass:=⟨t,b.mass.hi⟩})

def Cover.check (L : ℚ) (b : Row) : Cover → Bool
  | .leaf => decide (price b L < allowance b)
  | .ratio x y => x.check L {b with ratio:=b.ratio.left} && y.check L {b with ratio:=b.ratio.right}
  | .mass x y => x.check L {b with mass:=b.mass.left} && y.check L {b with mass:=b.mass.right}
  | .threshold x y => x.check L (splitMass b 300).1 && y.check L (splitMass b 300).2

/-- Transfer a successful subdivision to one of its enclosing exact rows. -/
theorem Cover.sound {L : ℚ} (c : Cover) (b : Row) {ρ Y : ℝ} (hρ : b.ratio.Contains ρ)
    (hY : b.mass.Contains Y) (h : c.check L b = true) :
    ∃ d : Row, d.radius=b.radius ∧ d.ratio.Contains ρ ∧ d.mass.Contains Y ∧ price d L < allowance d := by
  induction c generalizing b with
  | leaf => exact ⟨b,rfl,hρ,hY,of_decide_eq_true h⟩
  | ratio x y hx hy =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases Interval.cover hρ with hL | hR
    · exact hx {b with ratio:=b.ratio.left} hL hY h₁
    · exact hy {b with ratio:=b.ratio.right} hR hY h₂
  | mass x y hx hy =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases Interval.cover hY with hL | hR
    · exact hx {b with mass:=b.mass.left} hρ hL h₁
    · exact hy {b with mass:=b.mass.right} hρ hR h₂
  | threshold x y hx hy =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total Y 300 with hl | hr
    · exact hx (splitMass b 300).1 hρ ⟨hY.1,by simpa [splitMass] using hl⟩ h₁
    · exact hy (splitMass b 300).2 hρ ⟨by simpa [splitMass] using hr,hY.2⟩ h₂

open Lean Elab Term in
elab "ratioCover% " data:str : term => do
  let mut stack : List Expr := []
  for c in data.getString.toList do
    if c == 'L' then stack := mkConst ``Cover.leaf :: stack
    else
      let right :: left :: rest := stack | throwError "missing children"
      let name ← match c with
        | 'r' => pure ``Cover.ratio | 'y' => pure ``Cover.mass
        | 'b' => pure ``Cover.threshold | _ => throwError "unknown split"
      stack := mkApp2 (mkConst name) left right :: rest
  let [result] := stack | throwError "incomplete tree"
  return result

end Borcea.InnerRatioGrid
