import Borcea.QuarticFilters

namespace Borcea.QuarticEndpoint

open Borcea.FiniteCells

/-- The exact binary coordinates selected by the numerical witness proposer. -/
def gridWitness (x y : Int) (r : Nat) : DiskWitness :=
  ⟨(x:ℚ)/4294967296,(y:ℚ)/4294967296,(r:ℚ)/4294967296⟩

inductive Cover
  | filter (f : Filter)
  | disk (x y : Int) (r : Nat)
  | split (axis : Axis) (low high : Cover)

def Cover.check : Cover → Cell → Bool
  | .filter f,d => filterCheck d f
  | .disk x y r,d => diskCheck d (gridWitness x y r)
  | .split f low high,d =>
    low.check (d.halve Interval.left f) && high.check (d.halve Interval.right f)

/-- The real parameters of the normalized quartic family lying in a cell. -/
def Valid (d : Cell) : Prop :=
  ∀ b c : ℂ, CellBox d b c → ‖b‖≤1 → ‖c‖≤1 → |c.im|≤b.im → DiskConclusion b c

theorem Valid.join {d : Cell} (f : Axis)
    (hl : Valid (d.halve Interval.left f)) (hr : Valid (d.halve Interval.right f)) : Valid d := by
  intro b c hd hb hc hy
  rcases Cell.cover hd f with h | h
  · exact hl b c h hb hc hy
  · exact hr b c h hb hc hy

theorem Cover.sound (t : Cover) (d : Cell) (h : t.check d = true) : Valid d := by
  induction t generalizing d with
  | filter f => exact fun b c hd hb hc hy => filterCheck_sound d f hd hb hc hy h
  | disk x y r => exact fun b c hd _ _ _ => diskCheck_sound d (gridWitness x y r) hd h
  | split f low high hl hr =>
    have hs := Bool.and_eq_true_iff.mp h
    exact Valid.join f (hl _ hs.1) (hr _ hs.2)

def unitCell : Cell := ⟨⟨-1,1⟩,⟨0,1⟩,⟨-1,1⟩,⟨-1,1⟩⟩

theorem boxDisk_of_valid (h : Valid unitCell) : BoxDisk := by
  intro b c hb hc hy
  have hre (v : ℂ) (hv : ‖v‖≤1) := (abs_le.mp ((Complex.abs_re_le_norm v).trans hv))
  have him (v : ℂ) (hv : ‖v‖≤1) := (abs_le.mp ((Complex.abs_im_le_norm v).trans hv))
  have hmem : CellBox unitCell b c := by
    unfold CellBox unitCell Cell.Contains Interval.Contains
    norm_num
    exact ⟨hre b hb,⟨(abs_nonneg _).trans hy,(him b hb).2⟩,hre c hc,him c hc⟩
  exact h b c hmem hb hc hy

open Lean Elab Term in
elab "quarticCover% " chunks:str+ : term => do
  let mut stack : List Expr := []
  let mut number : Nat := 0
  let mut negative := false
  let mut coordinates : List Int := []
  let mut inWitness := false
  let intExpr (n : Int) := match n with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)
  for chunk in chunks do
    for ch in chunk.getString.toList do
      if inWitness then
        if ch == '-' then negative := true
        else if ch == ',' then
          coordinates := (if negative then -(number : Int) else (number : Int)) :: coordinates
          number := 0
          negative := false
        else if ch == ';' then
          let [y,x] := coordinates | throwError "expected two coordinates and a radius"
          if negative then throwError "negative radius"
          let w := mkApp3 (mkConst ``Cover.disk) (intExpr x) (intExpr y) (mkNatLit number)
          stack := w :: stack
          number := 0
          coordinates := []
          inWitness := false
        else if ch.isDigit then number := 36*number+(ch.toNat-'0'.toNat)
        else if 'a' ≤ ch ∧ ch ≤ 'z' then number := 36*number+(ch.toNat-'a'.toNat+10)
        else throwError "invalid base-36 digit"
      else if ch == 'W' then
        inWitness := true
      else if let some axis := (match ch with
        | 'x' => some ``Axis.a | 'y' => some ``Axis.r | 'u' => some ``Axis.s | 'v' => some ``Axis.m
        | _ => none) then
        let high :: low :: rest := stack | throwError "missing subdivision children"
        stack := mkApp3 (mkConst ``Cover.split) (mkConst axis) low high :: rest
      else if let some f := (match ch with
        | 'O' => some ``Filter.outside | 'L' => some ``Filter.localSquare
        | 'P' => some ``Filter.product | 'S' => some ``Filter.schur
        | _ => none) then
        stack := mkApp (mkConst ``Cover.filter) (mkConst f) :: stack
      else throwError "invalid quartic cover opcode"
  if inWitness then throwError "truncated root witness"
  let [t] := stack | throwError "incomplete quartic cover"
  return t

end Borcea.QuarticEndpoint
