import Borcea.EndpointSmallMassGrid

namespace Borcea.OuterWindow

/-- Rational bounds on the mass, normalized first and second moments, the
primitive cost and the integration endpoint for one parameter box. -/
structure Box where
  lo : ℚ
  hi : ℚ
  rl : ℚ
  ru : ℚ
  c : ℚ
  v : ℚ
  p : ℚ
  h : ℚ

def count : ℕ := 128
def node (b : Box) (j : ℕ) : ℚ := b.h*j/count
def rad (b : Box) := (b.h^2-2*b.ru*b.h)/(2*(1+b.h))
def slope (b : Box) := (b.h^2+2*b.h-2*b.ru)/(2*(1+b.h)^2)
def far (b : Box) := b.rl*b.h+b.c*b.h^2/2
def gaussDen (b : Box) := b.rl+b.h*b.c
def curve (b : Box) (t : ℚ) := b.c/2-t/(3*(1-t))
def score (b : Box) (j : ℕ) :=
  b.lo*(b.rl*node b j + (node b j)^2*curve b (node b (j+1)))
def area (b : Box) (j : ℕ) := ((node b (j+1))^4-(node b j)^4)/4
def step (b : Box) (j : ℕ) :=
  area b j * (b.hi/(3*(1-node b (j+1)))) * SmallMassGrid.negExp (score b j)
def bound (b : Box) :=
  b.v/300*b.p + b.v * ((∑ j ∈ Finset.range count, step b j) +
    SmallMassGrid.negExp (b.lo*rad b)/(b.lo*slope b) +
    SmallMassGrid.negExp (b.lo*far b)/(b.lo*gaussDen b))

def Valid (b : Box) : Prop :=
  0<b.lo ∧ 0≤b.rl ∧ 0≤b.c ∧ 0<b.h ∧ b.h<1 ∧ 0≤curve b b.h ∧
  0≤rad b ∧ 0<slope b ∧ 0<gaussDen b ∧ 0≤b.v ∧ 0≤b.p ∧ bound b<89/100
instance (b : Box) : Decidable (Valid b) := by unfold Valid; infer_instance


/-- The remaining rational comparisons turn bounds on W and X/W into the
physical inputs of a window test. -/
def Physical (k P : ℚ) (b : Box) : Prop :=
  Valid b ∧ 0≤b.v-26/100*b.hi ∧ b.hi≤(b.v-26/100*b.hi)^2 ∧
    b.c≤max (82/100) (1-k*b.ru) ∧ P≤b.p
instance (k P : ℚ) (b : Box) : Decidable (Physical k P b) := by unfold Physical; infer_instance

def Covered (k P wl wu rl ru : ℚ) : Prop := ∀ W r : ℝ,
  (wl:ℝ)≤W → W≤(wu:ℝ) → (rl:ℝ)≤r → r≤(ru:ℝ) →
  ∃ b, Physical k P b ∧ (b.lo:ℝ)≤W ∧ W≤(b.hi:ℝ) ∧ (b.rl:ℝ)≤r ∧ r≤(b.ru:ℝ)

theorem single (k P : ℚ) (b : Box) (h : Physical k P b) :
    Covered k P b.lo b.hi b.rl b.ru :=
  fun _ _ wl wu rl ru => ⟨b,h,wl,wu,rl,ru⟩

theorem splitW {k P wl wu rl ru : ℚ} (m : ℚ)
    (left : Covered k P wl m rl ru) (right : Covered k P m wu rl ru) :
    Covered k P wl wu rl ru := by
  intro W r hw hu hr hs
  rcases le_total W (m:ℝ) with hm|hm
  · exact left W r hw hm hr hs
  · exact right W r hm hu hr hs

theorem splitR {k P wl wu rl ru : ℚ} (m : ℚ)
    (left : Covered k P wl wu rl m) (right : Covered k P wl wu m ru) :
    Covered k P wl wu rl ru := by
  intro W r hw hu hr hs
  rcases le_total r (m:ℝ) with hm|hm
  · exact left W r hw hu hr hm
  · exact right W r hw hu hm hs

end Borcea.OuterWindow

