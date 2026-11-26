import Borcea.SmallFiniteChecks

/-! A quadrature panel needs one of the four proved majorants. Its certificate
stores the index of the selected majorant in two bits. The choice may be made
outside Lean because every choice bounds the minimum in the original checker. -/
namespace Borcea.LowDegreeCover.SmallPanelChoices

open BorceaVariance FiniteCells FiniteExclusions ProjectedQuadrature
open Certificate (quadraticValue linearValue upperHalfPower upperPower retainedBaseRat)

set_option maxHeartbeats 2000000

def panel (choice m : ℕ) (s H A K ah l u : ℚ) : ℚ :=
  let d := max 0 (1-ah*u)
  let v := quadraticValue H A
  let e := linearValue K
  let p := fun x => upperHalfPower precision x (m-1)
  let k := fun x => upperPower precision x (m-1)
  let chord := QuadraticTangZhang.chordOne l u
  match choice with
  | 0 => (m:ℚ)*cb m s*chord (p (v l)) (p (v u))
  | 1 => (m:ℚ)*cl m s*chord (k (e l)) (k (e u))
  | 2 => (m:ℚ)*s*chord (p (retainedBaseRat m (d^2) (v l))) (p (retainedBaseRat m (d^2) (v u)))
  | _ => (m:ℚ)*s*chord (k (retainedBaseRat m d (e l))) (k (retainedBaseRat m d (e u)))

theorem segment_le_panel (choice m : ℕ) (s H A K ah l u : ℚ) :
    segment m s H A K ah l u ≤ panel choice m s H A K ah l u := by
  rcases choice with _|k
  · exact (min_le_left _ _).trans (min_le_left _ _)
  rcases k with _|k
  · exact (min_le_left _ _).trans (min_le_right _ _)
  rcases k with _|k
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def remainder (bits m N : ℕ) (b : Box) (H K : ℚ) : ℚ :=
  ∑ j ∈ Finset.range N,
    panel (bits / 4^j % 4) m b.sh H b.betaAA K b.ah (grid N j) (grid N (j+1))

theorem remainder_le (bits m N : ℕ) (b : Box) (H K : ℚ) :
    smallRemainder m N b H K ≤ remainder bits m N b H K :=
  Finset.sum_le_sum fun _ _ => segment_le_panel ..

def quad (bits m N : ℕ) (b : Cell) (V H f E : ℚ) : Bool :=
  let K := smallFactor m b.box V H f
  let regular := K^m + ((m:ℚ)/(m+1))*(b.m.hi*b.box.rh*(upperRoot b.box.sh)^m)
  decide (0<N ∧ 0≤b.box.al ∧ 0≤b.box.sl ∧
    min regular E + b.box.ah^2 * remainder bits m N b.box H K < 1)

theorem quad_sound {bits m N : ℕ} {b : Cell} {V H f E : ℚ}
    (h : quad bits m N b V H f E = true) : smallQuadrature m N b V H f E = true := by
  let K := smallFactor m b.box V H f
  let C := min (K^m+((m:ℚ)/(m+1))*(b.m.hi*b.box.rh*(upperRoot b.box.sh)^m)) E
  change decide (0<N ∧ 0≤b.box.al ∧ 0≤b.box.sl ∧ C+b.box.ah^2*remainder bits m N b.box H K<1)=true at h
  change decide (0<N ∧ 0≤b.box.al ∧ 0≤b.box.sl ∧ C+b.box.ah^2*smallRemainder m N b.box H K<1)=true
  obtain ⟨hN,ha,hs,hlt⟩ := of_decide_eq_true h
  have hR := remainder_le bits m N b.box H K
  exact decide_eq_true ⟨hN,ha,hs,(add_le_add (le_refl C) (mul_le_mul_of_nonneg_left hR
    (sq_nonneg b.box.ah))).trans_lt hlt⟩

def applyQuad {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) (q : ℕ → Cell → ℚ → ℚ → ℚ → ℚ → Bool) : Bool :=
  let N := h.code / 32 % 128
  let energy := tbl.energy (h.code / 4096 % 1024)
  let x := h.code / 4398046511104
  let U := energy.cap
  let V := varianceBound m b.box U
  if energy.mass≤b.m.lo ∧ 0≤b.a.lo then
    match smallJensen? tbl.toDegreeTables (h.code / 4194304 % 1048576) b U with
    | none => false
    | some J =>
      let pow := tbl.powers (x/1024%4096)
      let path := tbl.paths (x/4194304%1048576)
      let post := x/4398046511104
      let f := tbl.factors (post%4096)
      let sec := tbl.masses (post/4096)
      let improve := fun R => improveRadial m b (improveGeometric b V R)
      let next := fun id R => match ordinaryTraceCap? ord id pow tbl.logN b (improve R) with
        | some v => some v
        | none => secondaryTrace? ord id sec tbl.logN b (improve R)
      let st := supportPath m next crit b V J path
      decide (0≤b.box.al ∧ 0≤b.box.rl) &&
        q N b V (phaseFloor b.box V (improve st.R)) f (EndpointTerms.derivativeEnd m b)
  else false

theorem applyQuad_sound {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) (bits : ℕ) (hr : h.rule=14)
    (ok : applyQuad tbl ord crit h b (quad bits m)=true) : smallFiniteChecks tbl ord crit h b=true := by
  have orig : smallFiniteChecks tbl ord crit h b = applyQuad tbl ord crit h b (smallQuadrature m) := by
    dsimp only [smallFiniteChecks,smallChecks,applyQuad]
    simp only [hr, show ¬(14:ℕ)=23 by decide, show ¬(14:ℕ)=22 by decide,
      show ¬(14:ℕ)=17 by decide, false_and, ite_false, ite_true]
    by_cases hE : (tbl.energy (h.code / 4096 % 1024)).mass ≤ b.m.lo ∧ 0 ≤ b.a.lo
    · simp only [hE]
      cases smallJensen? tbl.toDegreeTables (h.code/4194304%1048576) b
        (tbl.energy (h.code/4096%1024)).cap <;> rfl
    · simp only [hE, ite_false]
  rw [orig]
  dsimp only [applyQuad] at ok ⊢
  split
  · rename_i hE
    rw [ite_eq_left hE] at ok
    split
    · rename_i hJ
      rw [hJ] at ok
      contradiction
    · rename_i J hJ
      rw [hJ] at ok
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1,quad_sound (Bool.and_eq_true_iff.mp ok).2⟩
  · rename_i hE
    rw [ite_eq_right hE] at ok
    contradiction

def leaf {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (packed : Hint) (b : Cell) : Bool :=
  let h : Hint := ⟨packed.code % 2^128⟩
  if h.rule=14 then applyQuad tbl ord crit h b (quad (packed.code / 2^128) m)
  else smallFiniteChecks tbl ord crit h b

theorem covered {m : ℕ} (hm : 7≤m+1) (hn : m+1≤23)
    (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (t : Tree) (b : Cell) (ok : checks (leaf tbl ord crit) t b=true) : SmallCovered m b := by
  intro w hz hv hf c hc hw
  apply excludes _ t ok hw
  intro hint cell pass within
  let h : Hint := ⟨hint.code % 2^128⟩
  apply SmallCovered.of_finiteChecks hm hn tbl ord crit (.leaf h.code) cell _ w hz hv hf c hc within
  change smallFiniteChecks tbl ord crit h cell=true
  dsimp only [leaf] at pass
  split at pass
  · exact applyQuad_sound tbl ord crit h cell _ (by assumption) pass
  · exact pass

end Borcea.LowDegreeCover.SmallPanelChoices
