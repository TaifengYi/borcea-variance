import Borcea.EndpointProfileCover
import Borcea.EndpointSplitBoxes
import Borcea.EndpointMiddleDeviation300

namespace Borcea.EndpointProfile

def centralCheck (b : Box) : Cover → Bool
  | .leaf => enhancedAccepts b
  | .split ax x l r => centralCheck (leftBox ax x b) l && centralCheck (rightBox ax x b) r

theorem centralCover_sound {a s u : ℝ} (tree : Cover) (b : Box) (hc : centralCheck b tree = true)
    (hf : fits b a s u) : ∃ c : Box, enhancedAccepts c=true ∧ fits c a s u := by
  induction tree generalizing b with
  | leaf => exact ⟨b,hc,hf⟩
  | split ax x l r il ir =>
    simp only [centralCheck,Bool.and_eq_true] at hc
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

namespace Central

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def tile0 : Cover := (.split .gap 0.03125 .leaf (.split .gap 0.046875 .leaf (.split .reciprocalMass 0.57 .leaf (.split .radius 1.25 .leaf .leaf))))
private theorem ok0 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0, 0.0625⟩ tile0 = true := by decide +kernel

private def tile1 : Cover := (.split .reciprocalMass 0.57 .leaf (.split .reciprocalMass 0.785 .leaf (.split .radius 1.05 .leaf .leaf)))
private theorem ok1 : centralCheck ⟨0.85, 1.25, 0.14, 1, 0.0625, 0.078125⟩ tile1 = true := by decide +kernel

private def tile2 : Cover := (.split .radius 1.45 (.split .reciprocalMass 0.57 .leaf .leaf) (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf))
private theorem ok2 : centralCheck ⟨1.25, 1.65, 0.14, 1, 0.0625, 0.078125⟩ tile2 = true := by decide +kernel

private def tile3 : Cover := .split .radius 1.25 tile1 tile2
private theorem ok3 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.0625, 0.078125⟩ tile3 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok1, ok2⟩

private def tile4 : Cover := (.split .radius 1.25 (.split .reciprocalMass 0.57 .leaf (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf))) (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .reciprocalMass 0.785 .leaf .leaf)))
private theorem ok4 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.078125, 0.09375⟩ tile4 = true := by decide +kernel

private def tile5 : Cover := .split .gap 0.078125 tile3 tile4
private theorem ok5 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.0625, 0.09375⟩ tile5 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok3, ok4⟩

private def tile6 : Cover := (.split .reciprocalMass 0.57 .leaf (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf)))
private theorem ok6 : centralCheck ⟨0.85, 1.25, 0.14, 1, 0.09375, 0.109375⟩ tile6 = true := by decide +kernel

private def tile7 : Cover := (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf)
private theorem ok7 : centralCheck ⟨1.25, 1.45, 0.14, 1, 0.09375, 0.109375⟩ tile7 = true := by decide +kernel

private def tile8 : Cover := (.split .radius 1.55 (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf))
private theorem ok8 : centralCheck ⟨1.45, 1.65, 0.14, 1, 0.09375, 0.109375⟩ tile8 = true := by decide +kernel

private def tile9 : Cover := .split .radius 1.45 tile7 tile8
private theorem ok9 : centralCheck ⟨1.25, 1.65, 0.14, 1, 0.09375, 0.109375⟩ tile9 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok7, ok8⟩

private def tile10 : Cover := .split .radius 1.25 tile6 tile9
private theorem ok10 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.09375, 0.109375⟩ tile10 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok6, ok9⟩

private def tile11 : Cover := (.split .radius 1.25 (.split .reciprocalMass 0.57 .leaf (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf))) (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .reciprocalMass 0.785 .leaf .leaf)))
private theorem ok11 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.109375, 0.125⟩ tile11 = true := by decide +kernel

private def tile12 : Cover := .split .gap 0.109375 tile10 tile11
private theorem ok12 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.09375, 0.125⟩ tile12 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok10, ok11⟩

private def tile13 : Cover := .split .gap 0.09375 tile5 tile12
private theorem ok13 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.0625, 0.125⟩ tile13 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok5, ok12⟩

private def tile14 : Cover := .split .gap 0.0625 tile0 tile13
private theorem ok14 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0, 0.125⟩ tile14 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok0, ok13⟩

private def tile15 : Cover := (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf (.split .radius 1.25 .leaf .leaf)) (.split .reciprocalMass 0.785 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.8925 .leaf .leaf) .leaf)))
private theorem ok15 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.125, 0.140625⟩ tile15 = true := by decide +kernel

private def tile16 : Cover := (.split .reciprocalMass 0.355 .leaf (.split .radius 1.25 (.split .radius 1.05 .leaf .leaf) .leaf))
private theorem ok16 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.140625, 0.15625⟩ tile16 = true := by decide +kernel

private def tile17 : Cover := (.split .radius 1.25 (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf)) (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok17 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.140625, 0.15625⟩ tile17 = true := by decide +kernel

private def tile18 : Cover := .split .reciprocalMass 0.57 tile16 tile17
private theorem ok18 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.140625, 0.15625⟩ tile18 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok16, ok17⟩

private def tile19 : Cover := .split .gap 0.140625 tile15 tile18
private theorem ok19 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.125, 0.15625⟩ tile19 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok15, ok18⟩

private def tile20 : Cover := (.split .reciprocalMass 0.57 (.split .reciprocalMass 0.355 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.4625 .leaf .leaf) .leaf)) (.split .reciprocalMass 0.785 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.8925 .leaf .leaf) .leaf)))
private theorem ok20 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.15625, 0.171875⟩ tile20 = true := by decide +kernel

private def tile21 : Cover := (.split .reciprocalMass 0.355 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.4625 .leaf .leaf) .leaf))
private theorem ok21 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.171875, 0.1875⟩ tile21 = true := by decide +kernel

private def tile22 : Cover := (.split .reciprocalMass 0.785 .leaf (.split .radius 1.25 (.split .radius 1.05 (.split .reciprocalMass 0.8925 .leaf .leaf) .leaf) (.split .radius 1.45 .leaf .leaf)))
private theorem ok22 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.171875, 0.1875⟩ tile22 = true := by decide +kernel

private def tile23 : Cover := .split .reciprocalMass 0.57 tile21 tile22
private theorem ok23 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.171875, 0.1875⟩ tile23 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok21, ok22⟩

private def tile24 : Cover := .split .gap 0.171875 tile20 tile23
private theorem ok24 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.15625, 0.1875⟩ tile24 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok20, ok23⟩

private def tile25 : Cover := .split .gap 0.15625 tile19 tile24
private theorem ok25 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.125, 0.1875⟩ tile25 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok19, ok24⟩

private def tile26 : Cover := (.split .reciprocalMass 0.355 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.4625 .leaf .leaf) .leaf))
private theorem ok26 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.1875, 0.203125⟩ tile26 = true := by decide +kernel

private def tile27 : Cover := (.split .reciprocalMass 0.785 .leaf (.split .radius 1.25 (.split .radius 1.05 (.split .reciprocalMass 0.8925 .leaf .leaf) .leaf) (.split .radius 1.45 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf))))
private theorem ok27 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.1875, 0.203125⟩ tile27 = true := by decide +kernel

private def tile28 : Cover := .split .reciprocalMass 0.57 tile26 tile27
private theorem ok28 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.1875, 0.203125⟩ tile28 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok26, ok27⟩

private def tile29 : Cover := (.split .reciprocalMass 0.355 .leaf .leaf)
private theorem ok29 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.203125, 0.21875⟩ tile29 = true := by decide +kernel

private def tile30 : Cover := .leaf
private theorem ok30 : centralCheck ⟨0.85, 1.65, 0.57, 0.785, 0.203125, 0.21875⟩ tile30 = true := by decide +kernel

private def tile31 : Cover := (.split .radius 1.25 (.split .radius 1.05 (.split .reciprocalMass 0.8925 .leaf .leaf) .leaf) (.split .radius 1.45 (.split .reciprocalMass 0.8925 .leaf .leaf) (.split .reciprocalMass 0.8925 .leaf (.split .radius 1.55 .leaf .leaf))))
private theorem ok31 : centralCheck ⟨0.85, 1.65, 0.785, 1, 0.203125, 0.21875⟩ tile31 = true := by decide +kernel

private def tile32 : Cover := .split .reciprocalMass 0.785 tile30 tile31
private theorem ok32 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.203125, 0.21875⟩ tile32 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok30, ok31⟩

private def tile33 : Cover := .split .reciprocalMass 0.57 tile29 tile32
private theorem ok33 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.203125, 0.21875⟩ tile33 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok29, ok32⟩

private def tile34 : Cover := .split .gap 0.203125 tile28 tile33
private theorem ok34 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.1875, 0.21875⟩ tile34 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok28, ok33⟩

private def tile35 : Cover := (.split .reciprocalMass 0.355 .leaf .leaf)
private theorem ok35 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.21875, 0.234375⟩ tile35 = true := by decide +kernel

private def tile36 : Cover := .leaf
private theorem ok36 : centralCheck ⟨0.85, 1.65, 0.57, 0.785, 0.21875, 0.234375⟩ tile36 = true := by decide +kernel

private def tile37 : Cover := (.split .radius 1.25 (.split .radius 1.05 (.split .reciprocalMass 0.8925 .leaf .leaf) (.split .reciprocalMass 0.8925 .leaf .leaf)) (.split .reciprocalMass 0.8925 .leaf (.split .reciprocalMass 0.94625 .leaf (.split .reciprocalMass 0.97313 .leaf .leaf))))
private theorem ok37 : centralCheck ⟨0.85, 1.65, 0.785, 1, 0.21875, 0.234375⟩ tile37 = true := by decide +kernel

private def tile38 : Cover := .split .reciprocalMass 0.785 tile36 tile37
private theorem ok38 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.21875, 0.234375⟩ tile38 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok36, ok37⟩

private def tile39 : Cover := .split .reciprocalMass 0.57 tile35 tile38
private theorem ok39 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.21875, 0.234375⟩ tile39 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok35, ok38⟩

private def tile40 : Cover := (.split .reciprocalMass 0.355 .leaf .leaf)
private theorem ok40 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.234375, 0.25⟩ tile40 = true := by decide +kernel

private def tile41 : Cover := (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf (.split .reciprocalMass 0.94625 .leaf (.split .radius 1.25 (.split .radius 1.05 .leaf (.split .radius 1.15 .leaf .leaf)) .leaf))))
private theorem ok41 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.234375, 0.25⟩ tile41 = true := by decide +kernel

private def tile42 : Cover := .split .reciprocalMass 0.57 tile40 tile41
private theorem ok42 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.234375, 0.25⟩ tile42 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok40, ok41⟩

private def tile43 : Cover := .split .gap 0.234375 tile39 tile42
private theorem ok43 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.21875, 0.25⟩ tile43 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok39, ok42⟩

private def tile44 : Cover := .split .gap 0.21875 tile34 tile43
private theorem ok44 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.1875, 0.25⟩ tile44 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok34, ok43⟩

private def tile45 : Cover := .split .gap 0.1875 tile25 tile44
private theorem ok45 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.125, 0.25⟩ tile45 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok25, ok44⟩

private def tile46 : Cover := .split .gap 0.125 tile14 tile45
private theorem ok46 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0, 0.25⟩ tile46 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok14, ok45⟩

private def tile47 : Cover := (.split .reciprocalMass 0.355 (.split .reciprocalMass 0.2475 .leaf (.split .radius 1.25 .leaf .leaf)) .leaf)
private theorem ok47 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.25, 0.265625⟩ tile47 = true := by decide +kernel

private def tile48 : Cover := .leaf
private theorem ok48 : centralCheck ⟨0.85, 1.65, 0.57, 0.785, 0.25, 0.265625⟩ tile48 = true := by decide +kernel

private def tile49 : Cover := .leaf
private theorem ok49 : centralCheck ⟨0.85, 1.65, 0.785, 0.8925, 0.25, 0.265625⟩ tile49 = true := by decide +kernel

private def tile50 : Cover := (.split .reciprocalMass 0.94625 .leaf (.split .reciprocalMass 0.97313 .leaf (.split .reciprocalMass 0.98657 .leaf (.split .reciprocalMass 0.99329 .leaf (.split .radius 1.25 (.split .radius 1.05 .leaf (.split .radius 1.15 .leaf .leaf)) .leaf)))))
private theorem ok50 : centralCheck ⟨0.85, 1.65, 0.8925, 1, 0.25, 0.265625⟩ tile50 = true := by decide +kernel

private def tile51 : Cover := .split .reciprocalMass 0.8925 tile49 tile50
private theorem ok51 : centralCheck ⟨0.85, 1.65, 0.785, 1, 0.25, 0.265625⟩ tile51 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok49, ok50⟩

private def tile52 : Cover := .split .reciprocalMass 0.785 tile48 tile51
private theorem ok52 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.25, 0.265625⟩ tile52 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok48, ok51⟩

private def tile53 : Cover := .split .reciprocalMass 0.57 tile47 tile52
private theorem ok53 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.25, 0.265625⟩ tile53 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok47, ok52⟩

private def tile54 : Cover := (.split .reciprocalMass 0.355 .leaf .leaf)
private theorem ok54 : centralCheck ⟨0.85, 1.25, 0.14, 0.57, 0.265625, 0.28125⟩ tile54 = true := by decide +kernel

private def tile55 : Cover := (.split .radius 1.45 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .radius 1.55 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .reciprocalMass 0.355 (.split .reciprocalMass 0.2475 .leaf .leaf) .leaf)))
private theorem ok55 : centralCheck ⟨1.25, 1.65, 0.14, 0.57, 0.265625, 0.28125⟩ tile55 = true := by decide +kernel

private def tile56 : Cover := .split .radius 1.25 tile54 tile55
private theorem ok56 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.265625, 0.28125⟩ tile56 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok54, ok55⟩

private def tile57 : Cover := .leaf
private theorem ok57 : centralCheck ⟨0.85, 1.65, 0.57, 0.785, 0.265625, 0.28125⟩ tile57 = true := by decide +kernel

private def tile58 : Cover := .leaf
private theorem ok58 : centralCheck ⟨0.85, 1.65, 0.785, 0.8925, 0.265625, 0.28125⟩ tile58 = true := by decide +kernel

private def tile59 : Cover := (.split .reciprocalMass 0.94625 .leaf (.split .reciprocalMass 0.97313 .leaf (.split .reciprocalMass 0.98657 .leaf (.split .reciprocalMass 0.99329 .leaf (.split .radius 1.25 (.split .radius 1.05 (.split .radius 0.95 .leaf .leaf) .leaf) .leaf)))))
private theorem ok59 : centralCheck ⟨0.85, 1.65, 0.8925, 1, 0.265625, 0.28125⟩ tile59 = true := by decide +kernel

private def tile60 : Cover := .split .reciprocalMass 0.8925 tile58 tile59
private theorem ok60 : centralCheck ⟨0.85, 1.65, 0.785, 1, 0.265625, 0.28125⟩ tile60 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok58, ok59⟩

private def tile61 : Cover := .split .reciprocalMass 0.785 tile57 tile60
private theorem ok61 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.265625, 0.28125⟩ tile61 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok57, ok60⟩

private def tile62 : Cover := .split .reciprocalMass 0.57 tile56 tile61
private theorem ok62 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.265625, 0.28125⟩ tile62 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok56, ok61⟩

private def tile63 : Cover := .split .gap 0.265625 tile53 tile62
private theorem ok63 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.25, 0.28125⟩ tile63 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok53, ok62⟩

private def tile64 : Cover := (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .radius 1.45 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .radius 1.55 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf)))
private theorem ok64 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.28125, 0.296875⟩ tile64 = true := by decide +kernel

private def tile65 : Cover := .leaf
private theorem ok65 : centralCheck ⟨0.85, 1.65, 0.57, 0.785, 0.28125, 0.296875⟩ tile65 = true := by decide +kernel

private def tile66 : Cover := .leaf
private theorem ok66 : centralCheck ⟨0.85, 1.65, 0.785, 0.8925, 0.28125, 0.296875⟩ tile66 = true := by decide +kernel

private def tile67 : Cover := .leaf
private theorem ok67 : centralCheck ⟨0.85, 1.65, 0.8925, 0.94625, 0.28125, 0.296875⟩ tile67 = true := by decide +kernel

private def tile68 : Cover := (.split .reciprocalMass 0.97313 .leaf (.split .reciprocalMass 0.98657 .leaf (.split .reciprocalMass 0.99329 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.99665 .leaf (.split .radius 1.05 (.split .radius 0.95 .leaf .leaf) .leaf)) .leaf))))
private theorem ok68 : centralCheck ⟨0.85, 1.65, 0.94625, 1, 0.28125, 0.296875⟩ tile68 = true := by decide +kernel

private def tile69 : Cover := .split .reciprocalMass 0.94625 tile67 tile68
private theorem ok69 : centralCheck ⟨0.85, 1.65, 0.8925, 1, 0.28125, 0.296875⟩ tile69 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok67, ok68⟩

private def tile70 : Cover := .split .reciprocalMass 0.8925 tile66 tile69
private theorem ok70 : centralCheck ⟨0.85, 1.65, 0.785, 1, 0.28125, 0.296875⟩ tile70 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok66, ok69⟩

private def tile71 : Cover := .split .reciprocalMass 0.785 tile65 tile70
private theorem ok71 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.28125, 0.296875⟩ tile71 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok65, ok70⟩

private def tile72 : Cover := .split .reciprocalMass 0.57 tile64 tile71
private theorem ok72 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.28125, 0.296875⟩ tile72 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok64, ok71⟩

private def tile73 : Cover := (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .radius 1.45 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf))
private theorem ok73 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.296875, 0.3125⟩ tile73 = true := by decide +kernel

private def tile74 : Cover := .leaf
private theorem ok74 : centralCheck ⟨0.85, 1.65, 0.57, 0.785, 0.296875, 0.3125⟩ tile74 = true := by decide +kernel

private def tile75 : Cover := .leaf
private theorem ok75 : centralCheck ⟨0.85, 1.65, 0.785, 0.8925, 0.296875, 0.3125⟩ tile75 = true := by decide +kernel

private def tile76 : Cover := .leaf
private theorem ok76 : centralCheck ⟨0.85, 1.65, 0.8925, 0.94625, 0.296875, 0.3125⟩ tile76 = true := by decide +kernel

private def tile77 : Cover := .leaf
private theorem ok77 : centralCheck ⟨0.85, 1.65, 0.94625, 0.97313, 0.296875, 0.3125⟩ tile77 = true := by decide +kernel

private def tile78 : Cover := (.split .reciprocalMass 0.98657 .leaf (.split .reciprocalMass 0.99329 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.99665 .leaf (.split .radius 1.05 (.split .radius 0.95 (.split .radius 0.9 .leaf .leaf) .leaf) .leaf)) .leaf)))
private theorem ok78 : centralCheck ⟨0.85, 1.65, 0.97313, 1, 0.296875, 0.3125⟩ tile78 = true := by decide +kernel

private def tile79 : Cover := .split .reciprocalMass 0.97313 tile77 tile78
private theorem ok79 : centralCheck ⟨0.85, 1.65, 0.94625, 1, 0.296875, 0.3125⟩ tile79 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok77, ok78⟩

private def tile80 : Cover := .split .reciprocalMass 0.94625 tile76 tile79
private theorem ok80 : centralCheck ⟨0.85, 1.65, 0.8925, 1, 0.296875, 0.3125⟩ tile80 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok76, ok79⟩

private def tile81 : Cover := .split .reciprocalMass 0.8925 tile75 tile80
private theorem ok81 : centralCheck ⟨0.85, 1.65, 0.785, 1, 0.296875, 0.3125⟩ tile81 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok75, ok80⟩

private def tile82 : Cover := .split .reciprocalMass 0.785 tile74 tile81
private theorem ok82 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.296875, 0.3125⟩ tile82 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok74, ok81⟩

private def tile83 : Cover := .split .reciprocalMass 0.57 tile73 tile82
private theorem ok83 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.296875, 0.3125⟩ tile83 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok73, ok82⟩

private def tile84 : Cover := .split .gap 0.296875 tile72 tile83
private theorem ok84 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.28125, 0.3125⟩ tile84 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok72, ok83⟩

private def tile85 : Cover := .split .gap 0.28125 tile63 tile84
private theorem ok85 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.25, 0.3125⟩ tile85 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok63, ok84⟩

private def tile86 : Cover := (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .radius 1.45 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf))
private theorem ok86 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.3125, 0.328125⟩ tile86 = true := by decide +kernel

private def tile87 : Cover := .leaf
private theorem ok87 : centralCheck ⟨0.85, 1.65, 0.57, 0.785, 0.3125, 0.328125⟩ tile87 = true := by decide +kernel

private def tile88 : Cover := (.split .reciprocalMass 0.8925 .leaf (.split .reciprocalMass 0.94625 .leaf (.split .reciprocalMass 0.97313 .leaf (.split .reciprocalMass 0.98657 .leaf (.split .reciprocalMass 0.99329 .leaf (.split .radius 1.25 (.split .reciprocalMass 0.99665 .leaf .leaf) .leaf))))))
private theorem ok88 : centralCheck ⟨0.85, 1.65, 0.785, 1, 0.3125, 0.328125⟩ tile88 = true := by decide +kernel

private def tile89 : Cover := .split .reciprocalMass 0.785 tile87 tile88
private theorem ok89 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.3125, 0.328125⟩ tile89 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok87, ok88⟩

private def tile90 : Cover := .split .reciprocalMass 0.57 tile86 tile89
private theorem ok90 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.3125, 0.328125⟩ tile90 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok86, ok89⟩

private def tile91 : Cover := (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) (.split .radius 1.45 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf))
private theorem ok91 : centralCheck ⟨0.85, 1.65, 0.14, 0.57, 0.328125, 0.34375⟩ tile91 = true := by decide +kernel

private def tile92 : Cover := (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf (.split .reciprocalMass 0.94625 .leaf .leaf)))
private theorem ok92 : centralCheck ⟨0.85, 1.65, 0.57, 1, 0.328125, 0.34375⟩ tile92 = true := by decide +kernel

private def tile93 : Cover := .split .reciprocalMass 0.57 tile91 tile92
private theorem ok93 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.328125, 0.34375⟩ tile93 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok91, ok92⟩

private def tile94 : Cover := .split .gap 0.328125 tile90 tile93
private theorem ok94 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.3125, 0.34375⟩ tile94 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok90, ok93⟩

private def tile95 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf (.split .reciprocalMass 0.94625 .leaf .leaf))))
private theorem ok95 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.34375, 0.359375⟩ tile95 = true := by decide +kernel

private def tile96 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf)))
private theorem ok96 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.359375, 0.375⟩ tile96 = true := by decide +kernel

private def tile97 : Cover := .split .gap 0.359375 tile95 tile96
private theorem ok97 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.34375, 0.375⟩ tile97 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok95, ok96⟩

private def tile98 : Cover := .split .gap 0.34375 tile94 tile97
private theorem ok98 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.3125, 0.375⟩ tile98 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok94, ok97⟩

private def tile99 : Cover := .split .gap 0.3125 tile85 tile98
private theorem ok99 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.25, 0.375⟩ tile99 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok85, ok98⟩

private def tile100 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf)))
private theorem ok100 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.375, 0.390625⟩ tile100 = true := by decide +kernel

private def tile101 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf (.split .reciprocalMass 0.8925 .leaf .leaf)))
private theorem ok101 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.390625, 0.40625⟩ tile101 = true := by decide +kernel

private def tile102 : Cover := .split .gap 0.390625 tile100 tile101
private theorem ok102 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.375, 0.40625⟩ tile102 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok100, ok101⟩

private def tile103 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok103 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.40625, 0.421875⟩ tile103 = true := by decide +kernel

private def tile104 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok104 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.421875, 0.4375⟩ tile104 = true := by decide +kernel

private def tile105 : Cover := .split .gap 0.421875 tile103 tile104
private theorem ok105 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.40625, 0.4375⟩ tile105 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok103, ok104⟩

private def tile106 : Cover := .split .gap 0.40625 tile102 tile105
private theorem ok106 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.375, 0.4375⟩ tile106 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok102, ok105⟩
private def tile107 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok107 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.4375, 0.453125⟩ tile107 = true := by decide +kernel

private def tile108 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok108 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.453125, 0.46875⟩ tile108 = true := by decide +kernel

private def tile109 : Cover := .split .gap 0.453125 tile107 tile108
private theorem ok109 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.4375, 0.46875⟩ tile109 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok107, ok108⟩

private def tile110 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .reciprocalMass 0.355 (.split .reciprocalMass 0.2475 .leaf .leaf) .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok110 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.46875, 0.484375⟩ tile110 = true := by decide +kernel

private def tile111 : Cover := (.split .reciprocalMass 0.57 (.split .radius 1.25 (.split .radius 1.05 (.split .reciprocalMass 0.355 .leaf .leaf) .leaf) .leaf) (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok111 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.484375, 0.5⟩ tile111 = true := by decide +kernel

private def tile112 : Cover := .split .gap 0.484375 tile110 tile111
private theorem ok112 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.46875, 0.5⟩ tile112 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok110, ok111⟩

private def tile113 : Cover := .split .gap 0.46875 tile109 tile112
private theorem ok113 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.4375, 0.5⟩ tile113 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok109, ok112⟩

private def tile114 : Cover := .split .gap 0.4375 tile106 tile113
private theorem ok114 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.375, 0.5⟩ tile114 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok106, ok113⟩

private def tile115 : Cover := .split .gap 0.375 tile99 tile114
private theorem ok115 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.25, 0.5⟩ tile115 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok99, ok114⟩

private def tile116 : Cover := .split .gap 0.25 tile46 tile115
private theorem ok116 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0, 0.5⟩ tile116 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok46, ok115⟩

private def tile117 : Cover := (.split .gap 0.515625 (.split .reciprocalMass 0.57 .leaf (.split .reciprocalMass 0.785 .leaf .leaf)) (.split .reciprocalMass 0.57 .leaf (.split .reciprocalMass 0.785 .leaf .leaf)))
private theorem ok117 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.5, 0.53125⟩ tile117 = true := by decide +kernel

private def tile118 : Cover := (.split .reciprocalMass 0.57 .leaf (.split .reciprocalMass 0.785 .leaf .leaf))
private theorem ok118 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.53125, 0.5625⟩ tile118 = true := by decide +kernel

private def tile119 : Cover := .split .gap 0.53125 tile117 tile118
private theorem ok119 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.5, 0.5625⟩ tile119 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok117, ok118⟩

private def tile120 : Cover := (.split .reciprocalMass 0.57 .leaf .leaf)
private theorem ok120 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.5625, 0.625⟩ tile120 = true := by decide +kernel

private def tile121 : Cover := .split .gap 0.5625 tile119 tile120
private theorem ok121 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.5, 0.625⟩ tile121 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok119, ok120⟩

private def tile122 : Cover := (.split .reciprocalMass 0.57 .leaf .leaf)
private theorem ok122 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.625, 0.75⟩ tile122 = true := by decide +kernel

private def tile123 : Cover := .split .gap 0.625 tile121 tile122
private theorem ok123 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.5, 0.75⟩ tile123 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok121, ok122⟩

private def tile124 : Cover := (.split .reciprocalMass 0.57 .leaf .leaf)
private theorem ok124 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.75, 1⟩ tile124 = true := by decide +kernel

private def tile125 : Cover := .split .gap 0.75 tile123 tile124
private theorem ok125 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.5, 1⟩ tile125 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok123, ok124⟩

private def tile126 : Cover := (.split .reciprocalMass 0.57 .leaf .leaf)
private theorem ok126 : centralCheck ⟨0.85, 1.65, 0.14, 1, 1, 10⟩ tile126 = true := by decide +kernel

private def tile127 : Cover := .split .gap 1 tile125 tile126
private theorem ok127 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0.5, 10⟩ tile127 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok125, ok126⟩

private def tile128 : Cover := .split .gap 0.5 tile116 tile127
private theorem ok128 : centralCheck ⟨0.85, 1.65, 0.14, 1, 0, 10⟩ tile128 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok116, ok127⟩

theorem central_cover {a s u : ℝ} (hf : fits ⟨0.85, 1.65, 0.14, 1, 0, 10⟩ a s u) :
    ∃ c, enhancedAccepts c=true ∧ fits c a s u := centralCover_sound tile128 _ ok128 hf

end Central
end Borcea.EndpointProfile

namespace Borcea
open BorceaVariance

theorem EndpointViolation.central_deviation_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 17/20 ≤ a) (hA : a ≤ 33/20) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  exact exclusion_of_profile_cover hm v (al:=0.85) (ah:=1.65) (sl:=0.14) (uh:=10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    EndpointProfile.Central.central_cover (by norm_num; linarith) (by norm_num; linarith) ζ hζ
    (EndpointProfile.enhanced_excludes hm v ζ hζ)

end Borcea
