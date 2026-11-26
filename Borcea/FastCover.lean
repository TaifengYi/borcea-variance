import Borcea.LowDegreeCover
import Mathlib.Data.Rat.Cast.Order

/-! A physical exclusion may be reused on each subdivision cell contained in
its verified rectangle. The subdivision checker uses nonnegative integer
coordinates. Shared endpoints keep every split exhaustive even when its
integer midpoint is rounded. -/
namespace Borcea.LowDegreeCover.FastCover
open FiniteCells

def scale : ℕ := 2^32

structure Segment where
  lo : ℕ
  hi : ℕ
  deriving Inhabited

def coord (k : ℕ) : ℚ := (k:ℚ)/scale
def Segment.val (s : Segment) : Interval := ⟨coord s.lo, coord s.hi⟩
def Segment.below (s t : Segment) : Bool := decide (t.lo ≤ s.lo ∧ s.hi ≤ t.hi)
def Segment.half (s : Segment) (upper : Bool) : Segment :=
  let mid := (s.lo + s.hi)/2
  if upper then ⟨mid,s.hi⟩ else ⟨s.lo,mid⟩

private theorem coord_mono {i j : ℕ} (h : i ≤ j) : (coord i : ℝ) ≤ (coord j : ℝ) := by
  apply Rat.cast_le.mpr
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg scale)

theorem Segment.included {s t : Segment} (h : s.below t = true) {x : ℝ}
    (hx : s.val.Contains x) : t.val.Contains x := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true h
  exact ⟨(coord_mono lo).trans hx.1,hx.2.trans (coord_mono hi)⟩

theorem Segment.cover {s : Segment} {x : ℝ} (h : s.val.Contains x) :
    (s.half false).val.Contains x ∨ (s.half true).val.Contains x := by
  rcases le_total x ((coord ((s.lo+s.hi)/2) : ℚ) : ℝ) with hl | hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩

structure Region where
  a : Segment
  r : Segment
  s : Segment
  m : Segment
  deriving Inhabited

def Region.val (b : Region) : Cell := ⟨b.a.val,b.r.val,b.s.val,b.m.val⟩
def Region.below (b c : Region) : Bool :=
  b.a.below c.a && b.r.below c.r && b.s.below c.s && b.m.below c.m

theorem Region.included {b c : Region} {a r s m : ℝ} (h : b.below c = true)
    (hx : b.val.Contains a r s m) : c.val.Contains a r s m := by
  simp only [Region.below,Bool.and_eq_true] at h
  exact ⟨Segment.included h.1.1.1 hx.1,Segment.included h.1.1.2 hx.2.1,
    Segment.included h.1.2 hx.2.2.1,Segment.included h.2 hx.2.2.2⟩

def Region.half (b : Region) (d : Axis) (upper : Bool) : Region :=
  match d with
  | .a => {b with a := b.a.half upper}
  | .r => {b with r := b.r.half upper}
  | .s => {b with s := b.s.half upper}
  | .m => {b with m := b.m.half upper}

theorem Region.cover {b : Region} (d : Axis) {a r s m : ℝ} (hx : b.val.Contains a r s m) :
    (b.half d false).val.Contains a r s m ∨ (b.half d true).val.Contains a r s m := by
  rcases hx with ⟨ha,hr,hs,hm⟩
  cases d
  · rcases Segment.cover ha with h | h
    · exact Or.inl ⟨h,hr,hs,hm⟩
    · exact Or.inr ⟨h,hr,hs,hm⟩
  · rcases Segment.cover hr with h | h
    · exact Or.inl ⟨ha,h,hs,hm⟩
    · exact Or.inr ⟨ha,h,hs,hm⟩
  · rcases Segment.cover hs with h | h
    · exact Or.inl ⟨ha,hr,h,hm⟩
    · exact Or.inr ⟨ha,hr,h,hm⟩
  · rcases Segment.cover hm with h | h
    · exact Or.inl ⟨ha,hr,hs,h⟩
    · exact Or.inr ⟨ha,hr,hs,h⟩

def check (rows : ℕ → Region) : Tree → Region → Bool
  | .leaf i,b => b.below (rows i)
  | .split d l r,b => check rows l (b.half d false) && check rows r (b.half d true)

theorem covered (rows : ℕ → Region) (t : Tree) {b : Region}
    {a r s m : ℝ} (h : check rows t b = true) (hb : b.val.Contains a r s m) :
    ∃ i, (rows i).val.Contains a r s m := by
  induction t generalizing b with
  | leaf i => exact ⟨i,Region.included h hb⟩
  | split d l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases Region.cover d hb with h | h
    · exact ihl hl h
    · exact ihr hr h

structure Entry where
  hint : ℕ
  region : Region
  deriving Inhabited

inductive Bank where
  | one (value : Entry)
  | join (mid : ℕ) (l r : Bank)

def Bank.get : Bank → ℕ → Entry
  | .one e,_ => e
  | .join mid l r,i => if i < mid then l.get i else r.get i

def Bank.test (leaf : Hint → Cell → Bool) : Bank → Bool
  | .one e => leaf ⟨e.hint⟩ e.region.val
  | .join _ l r => l.test leaf && r.test leaf

theorem Bank.valid {leaf : Hint → Cell → Bool} (bank : Bank) (h : bank.test leaf = true)
    (i : ℕ) : leaf ⟨(bank.get i).hint⟩ (bank.get i).region.val = true := by
  induction bank with
  | one e => exact h
  | join mid l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    unfold Bank.get
    split
    · exact ihl hl
    · exact ihr hr

open Lean Elab Term in
elab "fastCoverBank% " start:num chunks:str+ : term => do
  let mut entries : Array Expr := #[]
  for chunk in chunks do
    for row in chunk.getString.splitOn " " do
      let items := (row.splitOn ",").filterMap String.toNat?
      let [h,al,ah,rl,rh,sl,sh,ml,mh] := items | throwError "expected nine integers in a region"
      let seg := fun x y => mkApp2 (mkConst ``Segment.mk) (mkNatLit x) (mkNatLit y)
      let box := mkApp4 (mkConst ``Region.mk) (seg al ah) (seg rl rh) (seg sl sh) (seg ml mh)
      entries := entries.push (mkApp (mkConst ``Bank.one) (mkApp2 (mkConst ``Entry.mk) (mkNatLit h) box))
  if entries.isEmpty then throwError "empty region bank"
  let rec group (lo hi : ℕ) : TermElabM Expr := do
    if hi-lo ≤ 1 then return entries[lo]!
    let mid := (lo+hi)/2
    return mkApp3 (mkConst ``Bank.join) (mkNatLit (start.getNat+mid)) (← group lo mid) (← group mid hi)
  group 0 entries.size

end Borcea.LowDegreeCover.FastCover
