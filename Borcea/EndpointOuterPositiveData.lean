import Borcea.EndpointOuterWindowData
import Borcea.QuarticIntervals

namespace Borcea.OuterPositive
open FiniteCells OuterWindow

structure Region where
  a : Interval
  w : Interval
  r : Interval
  j : Interval

def markSlope (b : Region) : ℚ := if b.a.lo<3 then 5/2*b.a.hi-1 else 2*b.a.hi-1
def anglePrice (b : Region) : ℚ := if b.a.lo<3 then 0 else if b.a.lo<4 then (b.a.lo+2)/3 else b.a.lo-1
def massLo (b : Region) : ℚ := max 299 (max b.w.lo (100*b.w.lo*b.r.lo))
def massHi (b : Region) : ℚ := min 5000 (min (300*b.w.hi*b.r.hi)
  (b.w.hi*(b.a.hi+markSlope b*b.r.hi-anglePrice b*b.j.lo)))
def angleHi (b : Region) : ℚ := min b.j.hi (min ((2+2/b.a.lo)*b.r.hi)
  (if anglePrice b=0 then 1 else (b.a.hi+markSlope b*b.r.hi-massLo b/b.w.hi)/anglePrice b))
def curveFloor (b : Region) := max (54/100) (1-2*angleHi b)
def gain (b : Region) : ℚ := if 3≤b.a.lo then 1/8 else 0
def primitiveMax (b : Region) : ℚ :=
  if 5≤b.a.lo then 1/10 else if 4≤b.a.lo then 1/5 else if 3≤b.a.lo then 21/50 else 3/4
structure Trial where
  h : ℚ
  root : ℚ
  moment : ℚ

def window (b : Region) (t : Trial) : Box :=
  ⟨b.w.lo,b.w.hi,b.r.lo,b.r.hi,curveFloor b,t.root+t.moment,0,t.h⟩
def signedRad (b : Region) (t : Trial) := rad (window b t)+gain b*b.r.lo*(1-t.h/3)
def signedSlope (b : Region) (t : Trial) := slope (window b t)-gain b*b.r.hi/3
def cost (b : Region) (t : Trial) :=
  let c := window b t
  c.v/(massLo b+1)*primitiveMax b+c.v*((∑j∈Finset.range count, step c j)+
    SmallMassGrid.negExp (b.w.lo*signedRad b t)/(b.w.lo*signedSlope b t)+
    SmallMassGrid.negExp (b.w.lo*far c)/(b.w.lo*gaussDen c))
def Good (b : Region) (t : Trial) : Prop :=
  let c := window b t
  0<b.w.lo ∧ 0≤b.r.lo ∧ 0≤b.j.lo ∧ 2≤b.a.lo ∧
  0≤t.root ∧ b.w.hi≤t.root^2 ∧ 0≤t.moment ∧
  2*massHi b*b.r.hi*b.w.hi ≤ b.a.lo*t.moment^2 ∧
  1/4≤t.h ∧ t.h<1 ∧ 0≤curve c t.h ∧ 0≤signedRad b t ∧ 0<signedSlope b t ∧
  0<gaussDen c ∧ cost b t<85/100
instance (b : Region) (t : Trial) : Decidable (Good b t) := by unfold Good;infer_instance
def Impossible (b : Region) : Prop := 2≤b.a.lo ∧ 0<b.w.lo ∧ 0≤b.r.lo ∧ 0≤b.j.lo ∧ (massHi b < massLo b ∨ angleHi b < b.j.lo)
instance (b : Region) : Decidable (Impossible b) := by unfold Impossible;infer_instance

def InBox (b : Region) (a w r j : ℝ) : Prop :=
  b.a.Contains a ∧ b.w.Contains w ∧ b.r.Contains r ∧ b.j.Contains j
def Covered (b : Region) : Prop := ∀ a w r j : ℝ, InBox b a w r j →
    ∃ d, InBox d a w r j ∧ (Impossible d ∨ ∃ t,Good d t)
theorem single (b : Region) (t : Trial) (ht : Good b t) : Covered b :=
  fun _ _ _ _ hb => ⟨b,hb,Or.inr ⟨t,ht⟩⟩
theorem empty (b : Region) (h : Impossible b) : Covered b := fun _ _ _ _ hb => ⟨b,hb,Or.inl h⟩

theorem splitA {l u : ℚ} {W R J : Interval} (k : ℚ)
    (left : Covered ⟨⟨l,k⟩,W,R,J⟩) (right : Covered ⟨⟨k,u⟩,W,R,J⟩) : Covered ⟨⟨l,u⟩,W,R,J⟩ := by
  intro a w r j ⟨ha,hw,hr,hj⟩
  rcases le_total a (k:ℝ) with hp|hp
  · exact left a w r j ⟨⟨ha.1,hp⟩,hw,hr,hj⟩
  · exact right a w r j ⟨⟨hp,ha.2⟩,hw,hr,hj⟩

theorem splitW {l u : ℚ} {A R J : Interval} (k : ℚ)
    (left : Covered ⟨A,⟨l,k⟩,R,J⟩) (right : Covered ⟨A,⟨k,u⟩,R,J⟩) : Covered ⟨A,⟨l,u⟩,R,J⟩ := by
  intro a w r j ⟨ha,hw,hr,hj⟩
  rcases le_total w (k:ℝ) with hp|hp
  · exact left a w r j ⟨ha,⟨hw.1,hp⟩,hr,hj⟩
  · exact right a w r j ⟨ha,⟨hp,hw.2⟩,hr,hj⟩

theorem splitR {l u : ℚ} {A W J : Interval} (k : ℚ)
    (left : Covered ⟨A,W,⟨l,k⟩,J⟩) (right : Covered ⟨A,W,⟨k,u⟩,J⟩) : Covered ⟨A,W,⟨l,u⟩,J⟩ := by
  intro a w r j ⟨ha,hw,hr,hj⟩
  rcases le_total r (k:ℝ) with hp|hp
  · exact left a w r j ⟨ha,hw,⟨hr.1,hp⟩,hj⟩
  · exact right a w r j ⟨ha,hw,⟨hp,hr.2⟩,hj⟩

theorem splitJ {l u : ℚ} {A W R : Interval} (k : ℚ)
    (left : Covered ⟨A,W,R,⟨l,k⟩⟩) (right : Covered ⟨A,W,R,⟨k,u⟩⟩) : Covered ⟨A,W,R,⟨l,u⟩⟩ := by
  intro a w r j ⟨ha,hw,hr,hj⟩
  rcases le_total j (k:ℝ) with hp|hp
  · exact left a w r j ⟨ha,hw,hr,⟨hj.1,hp⟩⟩
  · exact right a w r j ⟨ha,hw,hr,⟨hp,hj.2⟩⟩

end Borcea.OuterPositive
