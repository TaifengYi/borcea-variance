import Mathlib.Data.Real.Basic

/-! The exact dyadic subdivision used by the finite-register replay. A leaf's
source reason is retained as metadata. All exclusions are evaluated again. -/
namespace Borcea.FiniteCells

structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def Interval.Contains (I : Interval) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def Interval.left (I : Interval) : Interval := ⟨I.lo, (I.lo+I.hi)/2⟩
def Interval.right (I : Interval) : Interval := ⟨(I.lo+I.hi)/2, I.hi⟩

theorem Interval.cover {I : Interval} {x : ℝ} (h : I.Contains x) :
    I.left.Contains x ∨ I.right.Contains x := by
  rcases le_total x (((I.lo+I.hi)/2 : ℚ) : ℝ) with hx | hx
  · exact Or.inl ⟨h.1,hx⟩
  · exact Or.inr ⟨hx,h.2⟩

inductive Axis where | a | r | s | m
  deriving DecidableEq

structure Cell where
  a : Interval
  r : Interval
  s : Interval
  m : Interval
  deriving DecidableEq

def Cell.Contains (c : Cell) (a r s m : ℝ) : Prop :=
  c.a.Contains a ∧ c.r.Contains r ∧ c.s.Contains s ∧ c.m.Contains m

def Cell.halve (c : Cell) (f : Interval → Interval) : Axis → Cell
  | .a => { c with a := f c.a }
  | .r => { c with r := f c.r }
  | .s => { c with s := f c.s }
  | .m => { c with m := f c.m }

theorem Cell.cover {c : Cell} {a r s m : ℝ} (h : c.Contains a r s m) (axis : Axis) :
    (c.halve Interval.left axis).Contains a r s m ∨
    (c.halve Interval.right axis).Contains a r s m := by
  obtain ⟨ha,hr,hs,hm⟩ := h
  cases axis
  · rcases Interval.cover ha with h | h
    · exact Or.inl ⟨h,hr,hs,hm⟩
    · exact Or.inr ⟨h,hr,hs,hm⟩
  · rcases Interval.cover hr with h | h
    · exact Or.inl ⟨ha,h,hs,hm⟩
    · exact Or.inr ⟨ha,h,hs,hm⟩
  · rcases Interval.cover hs with h | h
    · exact Or.inl ⟨ha,hr,h,hm⟩
    · exact Or.inr ⟨ha,hr,h,hm⟩
  · rcases Interval.cover hm with h | h
    · exact Or.inl ⟨ha,hr,hs,h⟩
    · exact Or.inr ⟨ha,hr,hs,h⟩

inductive Tree where
  | leaf (sourceReason : Nat)
  | split (axis : Axis) (low high : Tree)

/- Expand a compact postfix certificate into transparent tree constructors.
Letters x, y and z denote extra proposed bisections along a, r and s. -/
open Lean Elab Term in
elab "dyadicTree% " chunks:str+ : term => do
  let mut stack : List Expr := []
  for chunk in chunks do
    for c in chunk.getString.toList do
      let axis := match c with
        | 'a' | 'x' => some ``Axis.a
        | 'r' | 'y' => some ``Axis.r
        | 's' | 'z' => some ``Axis.s
        | 'm' => some ``Axis.m
        | _ => none
      if let some d := axis then
        let high :: low :: rest := stack | throwError "missing children in subdivision"
        stack := mkApp3 (mkConst ``Tree.split) (mkConst d) low high :: rest
      else if 'B' ≤ c ∧ c ≤ 'T' then
        stack := mkApp (mkConst ``Tree.leaf) (mkNatLit (c.toNat-'A'.toNat)) :: stack
      else throwError "invalid character in subdivision"
  let [t] := stack | throwError "incomplete subdivision"
  return t

def Tree.remaining (reject : Cell → Bool) : Tree → Cell → List Cell
  | .leaf _, c => if reject c then [] else [c]
  | .split axis low high, c =>
    low.remaining reject (c.halve Interval.left axis) ++
    high.remaining reject (c.halve Interval.right axis)

/-- Every admissible point belongs to an explicitly retained leaf. -/
theorem Tree.cover_remaining {reject : Cell → Bool} {a r s m : ℝ}
    (hsound : ∀ c : Cell, c.Contains a r s m → reject c = false)
    (t : Tree) (c : Cell) (h : c.Contains a r s m) :
    ∃ b ∈ t.remaining reject c, b.Contains a r s m := by
  induction t generalizing c with
  | leaf i => exact ⟨c,by simp [Tree.remaining,hsound c h],h⟩
  | split axis low high ihl ihr =>
    rcases Cell.cover h axis with hl | hr
    · obtain ⟨b,hb,hp⟩ := ihl _ hl
      exact ⟨b,List.mem_append_left _ hb,hp⟩
    · obtain ⟨b,hb,hp⟩ := ihr _ hr
      exact ⟨b,List.mem_append_right _ hb,hp⟩

end Borcea.FiniteCells
