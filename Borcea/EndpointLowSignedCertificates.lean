import Borcea.EndpointProfileCover
import Borcea.EndpointLowSignedBoxes
import Borcea.EndpointCentralCertificates

namespace Borcea.EndpointProfile

def lowCheck (b : Box) : Cover → Bool
  | .leaf => lowAccepts b
  | .split ax x l r => lowCheck (leftBox ax x b) l && lowCheck (rightBox ax x b) r

theorem lowCover_sound {a s u : ℝ} (tree : Cover) (b : Box) (hc : lowCheck b tree = true)
    (hf : fits b a s u) : ∃ c : Box, lowAccepts c=true ∧ fits c a s u := by
  induction tree generalizing b with
  | leaf => exact ⟨b,hc,hf⟩
  | split ax x l r il ir =>
    simp only [lowCheck,Bool.and_eq_true] at hc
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

namespace Low

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def tile0 : Cover := .leaf
private theorem ok0 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0, 0.125⟩ tile0 = true := by decide +kernel

private def tile1 : Cover := .leaf
private theorem ok1 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.125, 0.15625⟩ tile1 = true := by decide +kernel

private def tile2 : Cover := .leaf
private theorem ok2 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.15625, 0.171875⟩ tile2 = true := by decide +kernel

private def tile3 : Cover := .leaf
private theorem ok3 : lowCheck ⟨0.12, 0.2, 0.69, 0.845, 0.171875, 0.1875⟩ tile3 = true := by decide +kernel

private def tile4 : Cover := .leaf
private theorem ok4 : lowCheck ⟨0.12, 0.2, 0.845, 0.9225, 0.171875, 0.1875⟩ tile4 = true := by decide +kernel

private def tile5 : Cover := .leaf
private theorem ok5 : lowCheck ⟨0.12, 0.2, 0.9225, 0.96125, 0.171875, 0.1875⟩ tile5 = true := by decide +kernel

private def tile6 : Cover := (.split .reciprocalMass 0.98063 .leaf (.split .reciprocalMass 0.99032 .leaf (.split .radius 0.16 .leaf (.split .reciprocalMass 0.99516 .leaf .leaf))))
private theorem ok6 : lowCheck ⟨0.12, 0.2, 0.96125, 1, 0.171875, 0.1875⟩ tile6 = true := by decide +kernel

private def tile7 : Cover := .split .reciprocalMass 0.96125 tile5 tile6
private theorem ok7 : lowCheck ⟨0.12, 0.2, 0.9225, 1, 0.171875, 0.1875⟩ tile7 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok5, ok6⟩

private def tile8 : Cover := .split .reciprocalMass 0.9225 tile4 tile7
private theorem ok8 : lowCheck ⟨0.12, 0.2, 0.845, 1, 0.171875, 0.1875⟩ tile8 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok4, ok7⟩

private def tile9 : Cover := .split .reciprocalMass 0.845 tile3 tile8
private theorem ok9 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.171875, 0.1875⟩ tile9 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok3, ok8⟩

private def tile10 : Cover := .split .gap 0.171875 tile2 tile9
private theorem ok10 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.15625, 0.1875⟩ tile10 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok2, ok9⟩

private def tile11 : Cover := .split .gap 0.15625 tile1 tile10
private theorem ok11 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.125, 0.1875⟩ tile11 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok1, ok10⟩

private def tile12 : Cover := .leaf
private theorem ok12 : lowCheck ⟨0.12, 0.2, 0.69, 0.845, 0.1875, 0.203125⟩ tile12 = true := by decide +kernel

private def tile13 : Cover := .leaf
private theorem ok13 : lowCheck ⟨0.12, 0.2, 0.845, 0.9225, 0.1875, 0.203125⟩ tile13 = true := by decide +kernel

private def tile14 : Cover := (.split .reciprocalMass 0.96125 .leaf (.split .reciprocalMass 0.98063 .leaf (.split .gap 0.19531 (.split .reciprocalMass 0.99032 .leaf .leaf) .leaf)))
private theorem ok14 : lowCheck ⟨0.12, 0.2, 0.9225, 1, 0.1875, 0.203125⟩ tile14 = true := by decide +kernel

private def tile15 : Cover := .split .reciprocalMass 0.9225 tile13 tile14
private theorem ok15 : lowCheck ⟨0.12, 0.2, 0.845, 1, 0.1875, 0.203125⟩ tile15 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok13, ok14⟩

private def tile16 : Cover := .split .reciprocalMass 0.845 tile12 tile15
private theorem ok16 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.1875, 0.203125⟩ tile16 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok12, ok15⟩

private def tile17 : Cover := .leaf
private theorem ok17 : lowCheck ⟨0.12, 0.2, 0.69, 0.845, 0.203125, 0.21875⟩ tile17 = true := by decide +kernel

private def tile18 : Cover := (.split .reciprocalMass 0.9225 .leaf (.split .reciprocalMass 0.96125 .leaf (.split .reciprocalMass 0.98063 .leaf (.split .gap 0.21094 .leaf .leaf))))
private theorem ok18 : lowCheck ⟨0.12, 0.2, 0.845, 1, 0.203125, 0.21875⟩ tile18 = true := by decide +kernel

private def tile19 : Cover := .split .reciprocalMass 0.845 tile17 tile18
private theorem ok19 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.203125, 0.21875⟩ tile19 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok17, ok18⟩

private def tile20 : Cover := .split .gap 0.203125 tile16 tile19
private theorem ok20 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.1875, 0.21875⟩ tile20 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok16, ok19⟩

private def tile21 : Cover := (.split .reciprocalMass 0.845 .leaf (.split .reciprocalMass 0.9225 .leaf (.split .reciprocalMass 0.96125 .leaf (.split .reciprocalMass 0.98063 .leaf .leaf))))
private theorem ok21 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.21875, 0.234375⟩ tile21 = true := by decide +kernel

private def tile22 : Cover := (.split .reciprocalMass 0.845 .leaf (.split .reciprocalMass 0.9225 .leaf (.split .reciprocalMass 0.96125 .leaf .leaf)))
private theorem ok22 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.234375, 0.25⟩ tile22 = true := by decide +kernel

private def tile23 : Cover := .split .gap 0.234375 tile21 tile22
private theorem ok23 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.21875, 0.25⟩ tile23 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok21, ok22⟩

private def tile24 : Cover := .split .gap 0.21875 tile20 tile23
private theorem ok24 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.1875, 0.25⟩ tile24 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok20, ok23⟩

private def tile25 : Cover := .split .gap 0.1875 tile11 tile24
private theorem ok25 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.125, 0.25⟩ tile25 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok11, ok24⟩

private def tile26 : Cover := .split .gap 0.125 tile0 tile25
private theorem ok26 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0, 0.25⟩ tile26 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok0, ok25⟩

private def tile27 : Cover := (.split .reciprocalMass 0.845 .leaf (.split .reciprocalMass 0.9225 .leaf (.split .reciprocalMass 0.96125 .leaf .leaf)))
private theorem ok27 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.25, 0.265625⟩ tile27 = true := by decide +kernel

private def tile28 : Cover := (.split .reciprocalMass 0.845 .leaf (.split .reciprocalMass 0.9225 .leaf .leaf))
private theorem ok28 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.265625, 0.28125⟩ tile28 = true := by decide +kernel

private def tile29 : Cover := .split .gap 0.265625 tile27 tile28
private theorem ok29 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.25, 0.28125⟩ tile29 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok27, ok28⟩

private def tile30 : Cover := (.split .reciprocalMass 0.845 .leaf (.split .reciprocalMass 0.9225 .leaf .leaf))
private theorem ok30 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.28125, 0.296875⟩ tile30 = true := by decide +kernel

private def tile31 : Cover := (.split .reciprocalMass 0.845 .leaf (.split .reciprocalMass 0.9225 .leaf .leaf))
private theorem ok31 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.296875, 0.3125⟩ tile31 = true := by decide +kernel

private def tile32 : Cover := .split .gap 0.296875 tile30 tile31
private theorem ok32 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.28125, 0.3125⟩ tile32 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok30, ok31⟩

private def tile33 : Cover := .split .gap 0.28125 tile29 tile32
private theorem ok33 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.25, 0.3125⟩ tile33 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok29, ok32⟩

private def tile34 : Cover := (.split .gap 0.328125 (.split .reciprocalMass 0.845 .leaf .leaf) (.split .reciprocalMass 0.845 .leaf .leaf))
private theorem ok34 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.3125, 0.34375⟩ tile34 = true := by decide +kernel

private def tile35 : Cover := (.split .gap 0.359375 (.split .reciprocalMass 0.845 .leaf .leaf) (.split .reciprocalMass 0.845 .leaf .leaf))
private theorem ok35 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.34375, 0.375⟩ tile35 = true := by decide +kernel

private def tile36 : Cover := .split .gap 0.34375 tile34 tile35
private theorem ok36 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.3125, 0.375⟩ tile36 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok34, ok35⟩

private def tile37 : Cover := .split .gap 0.3125 tile33 tile36
private theorem ok37 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.25, 0.375⟩ tile37 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok33, ok36⟩

private def tile38 : Cover := (.split .gap 0.4375 (.split .gap 0.40625 (.split .gap 0.390625 (.split .reciprocalMass 0.845 .leaf .leaf) .leaf) .leaf) .leaf)
private theorem ok38 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.375, 0.5⟩ tile38 = true := by decide +kernel

private def tile39 : Cover := .split .gap 0.375 tile37 tile38
private theorem ok39 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.25, 0.5⟩ tile39 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok37, ok38⟩

private def tile40 : Cover := .split .gap 0.25 tile26 tile39
private theorem ok40 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0, 0.5⟩ tile40 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok26, ok39⟩

private def tile41 : Cover := .leaf
private theorem ok41 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0.5, 102⟩ tile41 = true := by decide +kernel

private def tile42 : Cover := .split .gap 0.5 tile40 tile41
private theorem ok42 : lowCheck ⟨0.12, 0.2, 0.69, 1, 0, 102⟩ tile42 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok40, ok41⟩

theorem signed_low_cover {a s u : ℝ} (hf : fits ⟨0.12, 0.2, 0.69, 1, 0, 102⟩ a s u) :
    ∃ c, lowAccepts c=true ∧ fits c a s u := lowCover_sound tile42 _ ok42 hf

end Low
end Borcea.EndpointProfile

namespace Borcea
open BorceaVariance

theorem EndpointViolation.six_deviation_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  by_cases h0 : a≤3/25
  · exact v.three_twentyfifths_deviation_gt_from300 hm h0 ζ hζ
  by_cases h1 : a≤1/5
  · exact exclusion_of_profile_cover hm v (al:=0.12) (ah:=0.2) (sl:=0.69) (uh:=102)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      EndpointProfile.Low.signed_low_cover (by norm_num; linarith) (by norm_num; linarith) ζ hζ
      (EndpointProfile.low_excludes hm v h1 ζ hζ)
  by_cases h2 : a≤17/20
  · exact v.fifth_to_seventeen_twentieths_deviation_from300 hm (by linarith) h2 ζ hζ
  by_cases h3 : a≤33/20
  · exact v.central_deviation_gt_from300 hm (by linarith) h3 ζ hζ
  exact v.outer_deviation_gt_from300 hm (by linarith) hA ζ hζ

end Borcea
