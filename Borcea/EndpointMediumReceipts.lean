import Borcea.EndpointMediumRows

namespace Borcea.MediumShape
open FiniteCells

inductive Axis | radius | second | ratio | degree | angle
  deriving DecidableEq

def Box.coord (b : Box) : Axis→Interval
  | .radius=>b.radius | .second=>b.second | .ratio=>b.ratio | .degree=>b.degree | .angle=>b.angle

def Box.replace (b : Box) (d : Axis) (I : Interval) : Box := match d with
  | .radius=>{b with radius:=I} | .second=>{b with second:=I} | .ratio=>{b with ratio:=I}
  | .degree=>{b with degree:=I} | .angle=>{b with angle:=I}

def left (b : Box) (d : Axis) (t : ℚ) := b.replace d ⟨(b.coord d).lo,t⟩
def right (b : Box) (d : Axis) (t : ℚ) := b.replace d ⟨t,(b.coord d).hi⟩

theorem contains_split {b : Box} {a s ρ m j : ℝ} (h : b.Contains a s ρ m j)
    (d : Axis) (t : ℚ) : (left b d t).Contains a s ρ m j ∨ (right b d t).Contains a s ρ m j := by
  obtain ⟨hr,hs,hp,hm,hj⟩ := h
  cases d
  all_goals simp only [left,right,Box.replace,Box.coord]
  · rcases le_total a (t:ℝ) with lo|hi
    · exact Or.inl ⟨⟨hr.1,lo⟩,hs,hp,hm,hj⟩
    · exact Or.inr ⟨⟨hi,hr.2⟩,hs,hp,hm,hj⟩
  · rcases le_total s (t:ℝ) with lo|hi
    · exact Or.inl ⟨hr,⟨hs.1,lo⟩,hp,hm,hj⟩
    · exact Or.inr ⟨hr,⟨hi,hs.2⟩,hp,hm,hj⟩
  · rcases le_total ρ (t:ℝ) with lo|hi
    · exact Or.inl ⟨hr,hs,⟨hp.1,lo⟩,hm,hj⟩
    · exact Or.inr ⟨hr,hs,⟨hi,hp.2⟩,hm,hj⟩
  · rcases le_total m (t:ℝ) with lo|hi
    · exact Or.inl ⟨hr,hs,hp,⟨hm.1,lo⟩,hj⟩
    · exact Or.inr ⟨hr,hs,hp,⟨hi,hm.2⟩,hj⟩
  · rcases le_total j (t:ℝ) with lo|hi
    · exact Or.inl ⟨hr,hs,hp,hm,⟨hj.1,lo⟩⟩
    · exact Or.inr ⟨hr,hs,hp,hm,⟨hi,hj.2⟩⟩

inductive Receipt : Box → Prop
  | void (b : Box) (u : ℚ) (p : 0≤b.ratio.hi) (v : empty b u = true) : Receipt b
  | leaf (b : Box) (h : Coupon) (v : admitted b h = true) : Receipt b
  | fork (b : Box) (d : Axis) (t : ℚ) (x : Receipt (left b d t)) (y : Receipt (right b d t)) : Receipt b

theorem Receipt.join (b : Box) (d : Axis) (t : ℚ) {x y : Box}
    (l : Receipt x) (r : Receipt y) (hx : x=left b d t) (hy : y=right b d t) : Receipt b :=
  .fork b d t (hx ▸ l) (hy ▸ r)

end Borcea.MediumShape
