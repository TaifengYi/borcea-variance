import Borcea.SmallDegreeClosureGrid

namespace Borcea.QuarticEndpoint.Grid

open Borcea.FiniteCells

def Box.fast (x : Box) : Fast.RBox := ⟨⟨x.lo,44⟩,⟨x.hi,44⟩⟩
def Region.fast (d : Region) : Fast.Region :=
  ⟨d.b.re.fast,d.b.im.fast,d.c.re.fast,d.c.im.fast⟩

private theorem fast_mem {x : Box} {a : ℝ} (h : x.val.Contains ((unit:ℝ)*a)) :
    x.fast.val.Contains a := by
  have hs : 0 < (2^44:ℝ) := by positivity
  change ((x.lo:ℚ):ℝ) ≤ (unit:ℝ)*a ∧ (unit:ℝ)*a ≤ ((x.hi:ℚ):ℝ) at h
  unfold Interval.Contains Box.fast Fast.RBox.val D.val
  push_cast at h ⊢
  constructor
  · rw [div_le_iff₀ hs,mul_comm a]
    norm_num [unit] at h ⊢
    exact h.1
  · rw [le_div_iff₀ hs,mul_comm a]
    norm_num [unit] at h ⊢
    exact h.2

theorem filter_sound {d : Region} {f : Filter} {b c : ℂ} (hd : d.Contains b c)
    (hb : ‖b‖≤1) (hc : ‖c‖≤1) (ho : |c.im|≤b.im) (h : Fast.fcheck d.fast f=true) :
    Conclusion b c := by
  rcases hd with ⟨hb',hc'⟩
  have br := hb'.1
  have bi := hb'.2
  have cr := hc'.1
  have ci := hc'.2
  simp only [Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,
    add_zero,sub_zero] at br bi cr ci
  have hm : CellBox d.fast.val b c := ⟨fast_mem br,fast_mem bi,fast_mem cr,fast_mem ci⟩
  obtain ⟨v,hv,hv'⟩ := filterCheck_sound _ f hm hb hc ho ((Fast.fcheck_eq d.fast f).symm.trans h)
  exact ⟨v,hv,by nlinarith only [hv',sq_nonneg b.re,sq_nonneg ‖c‖]⟩

def Box.low (x : Box) : Box := ⟨x.lo,(x.lo+x.hi)/2⟩
def Box.high (x : Box) : Box := ⟨(x.lo+x.hi)/2,x.hi⟩
def Region.cut (d : Region) (f : Box → Box) : Axis → Region
  | .a => { d with b := { d.b with re := f d.b.re } }
  | .r => { d with b := { d.b with im := f d.b.im } }
  | .s => { d with c := { d.c with re := f d.c.re } }
  | .m => { d with c := { d.c with im := f d.c.im } }

theorem Box.cover {x : Box} {a : ℝ} (h : x.val.Contains a) :
    x.low.val.Contains a ∨ x.high.val.Contains a := by
  rcases le_total a ((((x.lo+x.hi)/2:ℤ):ℚ):ℝ) with h' | h'
  · exact Or.inl ⟨h.1,h'⟩
  · exact Or.inr ⟨h',h.2⟩

theorem Region.cover {d : Region} {b c : ℂ} (h : d.Contains b c) (a : Axis) :
    (d.cut Box.low a).Contains b c ∨ (d.cut Box.high a).Contains b c := by
  rcases h with ⟨⟨x,y⟩,u,v⟩
  cases a
  · rcases Box.cover x with l | r
    · exact Or.inl ⟨⟨l,y⟩,u,v⟩
    · exact Or.inr ⟨⟨r,y⟩,u,v⟩
  · rcases Box.cover y with l | r
    · exact Or.inl ⟨⟨x,l⟩,u,v⟩
    · exact Or.inr ⟨⟨x,r⟩,u,v⟩
  · rcases Box.cover u with l | r
    · exact Or.inl ⟨⟨x,y⟩,l,v⟩
    · exact Or.inr ⟨⟨x,y⟩,r,v⟩
  · rcases Box.cover v with l | r
    · exact Or.inl ⟨⟨x,y⟩,u,l⟩
    · exact Or.inr ⟨⟨x,y⟩,u,r⟩

def Valid (d : Region) : Prop := ∀ b c, d.Contains b c → ‖b‖≤1 → ‖c‖≤1 → |c.im|≤b.im → Conclusion b c
theorem Valid.join {d : Region} (a : Axis) (l : Valid (d.cut Box.low a)) (r : Valid (d.cut Box.high a)) :
    Valid d := by
  intro b c h hb hc ho
  exact (d.cover h a).elim (fun hl => l _ _ hl hb hc ho) (fun hr => r _ _ hr hb hc ho)

inductive Cover
  | filter (f : Filter)
  | disk (w : Witness)
  | split (a : Axis) (l r : Cover)

def Cover.check : Cover → Region → Bool
  | .filter f,d => Fast.fcheck d.fast f
  | .disk w,d => Grid.disk d w
  | .split a l r,d => l.check (d.cut Box.low a) && r.check (d.cut Box.high a)

theorem Cover.sound (t : Cover) (d : Region) (h : t.check d=true) : Valid d := by
  induction t generalizing d with
  | filter f => exact fun _ _ hd hb hc ho => filter_sound hd hb hc ho h
  | disk w => exact fun _ _ hd _ _ _ => disk_sound hd h
  | split a l r hl hr =>
    have hs := Bool.and_eq_true_iff.mp h
    exact Valid.join a (hl _ hs.1) (hr _ hs.2)

open Lean Elab Term in
elab "quarticGrid% " chunks:str+ : term => do
  let mut stack : List Expr := []
  let mut values : List Int := []
  let mut n := 0
  let mut neg := false
  let mut reading := false
  let intExpr (v : Int) := match v with
    | .ofNat k => mkApp (mkConst ``Int.ofNat) (mkNatLit k)
    | .negSucc k => mkApp (mkConst ``Int.negSucc) (mkNatLit k)
  for chunk in chunks do
    for ch in chunk.getString.toList do
      if reading then
        if ch == '-' then neg := true
        else if ch == ',' || ch == ';' then
          values := (if neg then -(n:Int) else (n:Int)) :: values
          n := 0
          neg := false
          if ch == ';' then
            let [x,y,r,d,e,l,h,q,t] := values.reverse | throwError "invalid quartic disk"
            let witness := mkAppN (mkConst ``Witness.mk)
              (#[intExpr x,intExpr y] ++ #[r,d,e,l,h,q,t].map (fun k => mkNatLit k.toNat))
            stack := mkApp (mkConst ``Cover.disk) witness :: stack
            reading := false
            values := []
        else if ch.isDigit then n := 36*n+(ch.toNat-'0'.toNat)
        else if 'a' ≤ ch ∧ ch ≤ 'z' then n := 36*n+(ch.toNat-'a'.toNat+10)
        else throwError "invalid quartic integer"
      else if ch == 'W' then reading := true
      else if let some a := (match ch with
        | 'x' => some ``Axis.a | 'y' => some ``Axis.r | 'u' => some ``Axis.s | 'v' => some ``Axis.m
        | _ => none) then
        let r :: l :: rest := stack | throwError "missing quartic subdivision"
        stack := mkApp3 (mkConst ``Cover.split) (mkConst a) l r :: rest
      else if let some f := (match ch with
        | 'O' => some ``Filter.outside | 'L' => some ``Filter.localSquare
        | 'P' => some ``Filter.product | 'S' => some ``Filter.schur | _ => none) then
        stack := mkApp (mkConst ``Cover.filter) (mkConst f) :: stack
      else throwError "invalid quartic opcode"
  if reading then throwError "truncated quartic disk"
  let [t] := stack | throwError "incomplete quartic cover"
  return t

end Borcea.QuarticEndpoint.Grid
