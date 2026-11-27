import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
open FiniteCells QuarticEndpoint.I InnerRatioGrid InnerSignedAnnulus

/-- Retain the dependence between the prefactor and the exponential rate as the mass varies. -/
def massCap (I : Interval) (f : ℚ) : ℚ :=
  if f≤0 then I.hi*FockArithmetic.expUp (-I.hi*f)
  else if 1≤I.lo*f then I.lo*FockArithmetic.expUp (-I.lo*f)
  else if I.hi*f≤1 then I.hi*FockArithmetic.expUp (-I.hi*f)
  else (46/125)/f

def coeff (b : Row) (S h : ℚ) : ℚ :=
  let u := b.radius.hi*h
  1+u*(b.ratio.hi*b.radius.hi+1/S-1)+u^2/(1-u)

def logRate (b : Row) (l h : ℚ) : ℚ :=
  (mul (mul ⟨l,h⟩ (sub (pt 1) ⟨l,h⟩))
    (sub b.ratio (mul (pt (curvature b)) ⟨l,h⟩))).lo

def massCell (b : Row) (S L l h : ℚ) : ℚ :=
  let p := phasePanel (High.base b S) l h
  let x := logRate b l h
  let y := massCap b.mass p
  let z := FockArithmetic.expUp (-L*l^2) * massCap b.mass x
  (if -b.mass.hi*x<1024 then min y z else y)*coeff b S h

def massWeight (b : Row) (S L : ℚ) (N j : ℕ) : ℕ :=
  let l := node N j
  let h := node N (j+1)
  ⌈1000000*(h^2-l^2)/2*massCell b S L l h⌉₊

def massPrefix (b : Row) (S L : ℚ) (N J : ℕ) : ℕ := ∑j∈Finset.range J,massWeight b S L N j

def massSection (b : Row) (S L : ℚ) (N off : ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => massSection b S L N off k + massWeight b S L N (off+k)

theorem mass_split (b : Row) (S L : ℚ) (N off len : ℕ) :
    massPrefix b S L N (off+len)=massPrefix b S L N off+massSection b S L N off len := by
  induction len with
  | zero => simp [massSection]
  | succ len ih =>
    rw [Nat.add_succ, show ∀j, massPrefix b S L N (j+1)=massPrefix b S L N j+massWeight b S L N j
      by intro j;simp [massPrefix,Finset.sum_range_succ],ih,massSection,Nat.add_assoc]

theorem mass_block_step {b : Row} {S L : ℚ} {N off len v w : ℕ}
    (h : massPrefix b S L N off≤v) (k : massSection b S L N off len≤w) :
    massPrefix b S L N (off+len)≤v+w := by rw [mass_split];exact Nat.add_le_add h k

inductive MassCovered : Region → Prop
  | row (g : Region) (S L limit t : ℚ) (e N J total : ℕ)
      (sm : MomentOK g S t e)
      (num : let b := g.window S
        0<N ∧ J≤N ∧ 0<S ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 1<b.degree.lo ∧ b.radius.hi<1 ∧
        0≤L ∧ L<1024 ∧ (FockArithmetic.expUp L*g.det.hi)^2≤b.degree.lo ∧ limit+(total:ℚ)/1000000<1)
      (sum : massPrefix (g.window S).row S L N J ≤ total)
      (term : LowEnd (g.window S) (node N J) limit g.det ⟨0,1⟩) : MassCovered g
  | split (g : Region) (axis : Axis) (mid : ℚ)
      (hl : MassCovered (g.left axis mid)) (hu : MassCovered (g.right axis mid)) : MassCovered g
  | checked (g : Region) (h : Valid g) : MassCovered g

end Borcea.InnerRadial