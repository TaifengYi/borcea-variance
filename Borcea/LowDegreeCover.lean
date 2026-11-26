import Borcea.FiniteCells

namespace Borcea.LowDegreeCover

open FiniteCells

/-- Source rule, refinement flag, and index of the support rows available at a leaf. -/
structure Hint where
  code : ℕ

def Hint.rule (h : Hint) := h.code % 32
def Hint.refined (h : Hint) := h.code % 64 ≥ 32
def Hint.rowSet (h : Hint) := h.code / 64

def inner : Cell := ⟨⟨0,5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩
def outer : Cell := ⟨⟨5,7⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

/-- A proposed leaf can cite support rows, but acceptance must be checked on its
actual four-dimensional box. In particular, every product split retains both faces. -/
def checks (leaf : Hint → Cell → Bool) : Tree → Cell → Bool
  | .leaf code, c => leaf ⟨code⟩ c
  | .split axis l r, c =>
    checks leaf l (c.halve Interval.left axis) && checks leaf r (c.halve Interval.right axis)

theorem excludes {a r s M : ℝ} {leaf : Hint → Cell → Bool}
    (sound : ∀ {h c}, leaf h c = true → c.Contains a r s M → False)
    (tree : Tree) {c : Cell} (pass : checks leaf tree c = true) (hc : c.Contains a r s M) : False := by
  induction tree generalizing c with
  | leaf code => exact sound pass hc
  | split axis l r ihl ihr =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp pass
    rcases Cell.cover hc axis with h | h
    · exact ihl hl h
    · exact ihr hr h

/-- A partial replay also covers its explicitly reported unfinished leaves. -/
def remaining (leaf : Hint → Cell → Bool) : Tree → Cell → List (Hint × Cell)
  | .leaf code, c => if leaf ⟨code⟩ c then [] else [(⟨code⟩,c)]
  | .split axis l r, c =>
    remaining leaf l (c.halve Interval.left axis) ++ remaining leaf r (c.halve Interval.right axis)

theorem remaining_cover {a r s M : ℝ} {leaf : Hint → Cell → Bool}
    (sound : ∀ {h c}, leaf h c = true → c.Contains a r s M → False)
    (tree : Tree) {c : Cell} (hc : c.Contains a r s M) :
    ∃ w ∈ remaining leaf tree c, w.2.Contains a r s M := by
  induction tree generalizing c with
  | leaf code =>
    have hf : leaf ⟨code⟩ c = false := Bool.eq_false_iff.mpr (fun hp => sound hp hc)
    exact ⟨(⟨code⟩,c),by simp [remaining,hf],hc⟩
  | split axis l r ihl ihr =>
    rcases Cell.cover hc axis with h | h
    · obtain ⟨w,hm,hw⟩ := ihl h
      exact ⟨w, List.mem_append_left _ hm, hw⟩
    · obtain ⟨w,hm,hw⟩ := ihr h
      exact ⟨w, List.mem_append_right _ hm, hw⟩

/- Postfix serialization. Natural number tokens encode a single leaf and
lower-case axis letters bisect the cell into two exhaustive closed halves. -/
open Lean Elab Term in
elab "lowDegreeTree% " chunks:str+ : term => do
  let mut stack : List Expr := []
  for chunk in chunks do
    for token in chunk.getString.splitOn " " do
      let axis := match token with
        | "a" => some ``Axis.a
        | "r" => some ``Axis.r
        | "s" => some ``Axis.s
        | "m" => some ``Axis.m
        | _ => none
      if let some axis := axis then
        let high :: low :: rest := stack | throwError "missing split child"
        stack := mkApp3 (mkConst ``Tree.split) (mkConst axis) low high :: rest
      else
        let some k := token.toNat? | throwError "invalid leaf code"
        stack := mkApp (mkConst ``Tree.leaf) (mkNatLit k) :: stack
  let [tree] := stack | throwError "incomplete subdivision"
  return tree

end Borcea.LowDegreeCover
