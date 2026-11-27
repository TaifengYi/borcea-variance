import Borcea.EndpointProfileBoxes

namespace Borcea.EndpointProfile

inductive Axis where
  | radius | reciprocalMass | gap
  deriving DecidableEq

inductive Cover where
  | leaf
  | split (axis : Axis) (x : ℚ) (left right : Cover)

def leftBox (axis : Axis) (x : ℚ) (b : Box) : Box :=
  match axis with
  | .radius => {b with ah := x}
  | .reciprocalMass => {b with sh := x}
  | .gap => {b with uh := x}

def rightBox (axis : Axis) (x : ℚ) (b : Box) : Box :=
  match axis with
  | .radius => {b with al := x}
  | .reciprocalMass => {b with sl := x}
  | .gap => {b with ul := x}

def check (b : Box) : Cover → Bool
  | .leaf => accepts b
  | .split ax x l r => check (leftBox ax x b) l && check (rightBox ax x b) r

theorem cover_sound {a s u : ℝ} (tree : Cover) (b : Box) (hc : check b tree = true)
    (hf : fits b a s u) : ∃ c : Box, accepts c=true ∧ fits c a s u := by
  induction tree generalizing b with
  | leaf => exact ⟨b,hc,hf⟩
  | split ax x l r il ir =>
    simp only [check,Bool.and_eq_true] at hc
    obtain ⟨al,ah,sl,sh,ul,uh⟩ := hf
    rcases ax with _ | _ | _
    · rcases le_total a (x:ℝ) with h | h
      · exact il _ hc.1 ⟨al,h,sl,sh,ul,uh⟩
      · exact ir _ hc.2 ⟨h,ah,sl,sh,ul,uh⟩
    · rcases le_total s (x:ℝ) with h | h
      · exact il _ hc.1 ⟨al,ah,sl,h,ul,uh⟩
      · exact ir _ hc.2 ⟨al,ah,h,sh,ul,uh⟩
    · rcases le_total u (x:ℝ) with h | h
      · exact il _ hc.1 ⟨al,ah,sl,sh,ul,h⟩
      · exact ir _ hc.2 ⟨al,ah,sl,sh,h,uh⟩

end Borcea.EndpointProfile
