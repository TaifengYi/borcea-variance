import Borcea.EndpointProfileCover

namespace Borcea.EndpointProfile

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def tile0 : Cover := (.split .reciprocalMass 0.64 .leaf (.split .radius 0.525 (.split .radius 0.3625 .leaf (.split .radius 0.44375 .leaf .leaf)) (.split .radius 0.6875 .leaf (.split .reciprocalMass 0.82 .leaf .leaf))))
private theorem ok0 : check ⟨0.2, 0.85, 0.28, 1, 0, 0.125⟩ tile0 = true := by decide +kernel

private def tile1 : Cover := (.split .radius 0.525 .leaf (.split .reciprocalMass 0.46 .leaf (.split .radius 0.6875 .leaf .leaf)))
private theorem ok1 : check ⟨0.2, 0.85, 0.28, 0.64, 0.125, 0.25⟩ tile1 = true := by decide +kernel

private def tile2 : Cover := .leaf
private theorem ok2 : check ⟨0.2, 0.3625, 0.64, 0.82, 0.125, 0.25⟩ tile2 = true := by decide +kernel

private def tile3 : Cover := (.split .radius 0.24063 .leaf (.split .radius 0.26094 .leaf .leaf))
private theorem ok3 : check ⟨0.2, 0.28125, 0.82, 0.91, 0.125, 0.25⟩ tile3 = true := by decide +kernel

private def tile4 : Cover := (.split .radius 0.21016 (.split .reciprocalMass 0.9325 .leaf (.split .radius 0.20508 .leaf .leaf)) .leaf)
private theorem ok4 : check ⟨0.2, 0.22032, 0.91, 0.955, 0.125, 0.1875⟩ tile4 = true := by decide +kernel

private def tile5 : Cover := (.split .gap 0.20313 (.split .radius 0.21016 (.split .reciprocalMass 0.9325 .leaf (.split .gap 0.19532 (.split .radius 0.20508 .leaf .leaf) .leaf)) .leaf) (.split .radius 0.21016 (.split .reciprocalMass 0.9325 .leaf (.split .gap 0.21094 .leaf .leaf)) .leaf))
private theorem ok5 : check ⟨0.2, 0.22032, 0.91, 0.955, 0.1875, 0.21875⟩ tile5 = true := by decide +kernel

private def tile6 : Cover := (.split .gap 0.23438 (.split .radius 0.21016 (.split .reciprocalMass 0.9325 (.split .radius 0.20508 .leaf .leaf) .leaf) .leaf) (.split .radius 0.21016 (.split .gap 0.24219 (.split .radius 0.20508 .leaf .leaf) .leaf) .leaf))
private theorem ok6 : check ⟨0.2, 0.22032, 0.91, 0.955, 0.21875, 0.25⟩ tile6 = true := by decide +kernel

private def tile7 : Cover := .split .gap 0.21875 tile5 tile6
private theorem ok7 : check ⟨0.2, 0.22032, 0.91, 0.955, 0.1875, 0.25⟩ tile7 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok5, ok6⟩

private def tile8 : Cover := .split .gap 0.1875 tile4 tile7
private theorem ok8 : check ⟨0.2, 0.22032, 0.91, 0.955, 0.125, 0.25⟩ tile8 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok4, ok7⟩

private def tile9 : Cover := (.split .gap 0.1875 .leaf (.split .gap 0.21875 .leaf .leaf))
private theorem ok9 : check ⟨0.22032, 0.24063, 0.91, 0.955, 0.125, 0.25⟩ tile9 = true := by decide +kernel

private def tile10 : Cover := .split .radius 0.22032 tile8 tile9
private theorem ok10 : check ⟨0.2, 0.24063, 0.91, 0.955, 0.125, 0.25⟩ tile10 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok8, ok9⟩

private def tile11 : Cover := (.split .gap 0.1875 .leaf (.split .gap 0.21875 (.split .gap 0.20313 .leaf .leaf) .leaf))
private theorem ok11 : check ⟨0.2, 0.21016, 0.955, 0.9775, 0.125, 0.25⟩ tile11 = true := by decide +kernel

private def tile12 : Cover := (.split .reciprocalMass 0.98875 .leaf (.split .radius 0.20508 (.split .reciprocalMass 0.99438 .leaf (.split .radius 0.20254 .leaf .leaf)) .leaf))
private theorem ok12 : check ⟨0.2, 0.21016, 0.9775, 1, 0.125, 0.1875⟩ tile12 = true := by decide +kernel

private def tile13 : Cover := (.split .reciprocalMass 0.98875 .leaf (.split .radius 0.20508 (.split .gap 0.19532 (.split .reciprocalMass 0.99438 .leaf (.split .radius 0.20254 .leaf .leaf)) (.split .reciprocalMass 0.99438 .leaf (.split .radius 0.20254 .leaf .leaf))) .leaf))
private theorem ok13 : check ⟨0.2, 0.21016, 0.9775, 1, 0.1875, 0.20313⟩ tile13 = true := by decide +kernel

private def tile14 : Cover := (.split .reciprocalMass 0.98875 .leaf (.split .radius 0.20508 (.split .gap 0.21094 (.split .reciprocalMass 0.99438 .leaf .leaf) (.split .reciprocalMass 0.99438 .leaf .leaf)) .leaf))
private theorem ok14 : check ⟨0.2, 0.21016, 0.9775, 1, 0.20313, 0.21875⟩ tile14 = true := by decide +kernel

private def tile15 : Cover := .split .gap 0.20313 tile13 tile14
private theorem ok15 : check ⟨0.2, 0.21016, 0.9775, 1, 0.1875, 0.21875⟩ tile15 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok13, ok14⟩

private def tile16 : Cover := (.split .gap 0.23438 (.split .reciprocalMass 0.98875 .leaf (.split .radius 0.20508 (.split .gap 0.22657 .leaf .leaf) .leaf)) (.split .reciprocalMass 0.98875 .leaf (.split .radius 0.20508 .leaf .leaf)))
private theorem ok16 : check ⟨0.2, 0.21016, 0.9775, 1, 0.21875, 0.25⟩ tile16 = true := by decide +kernel

private def tile17 : Cover := .split .gap 0.21875 tile15 tile16
private theorem ok17 : check ⟨0.2, 0.21016, 0.9775, 1, 0.1875, 0.25⟩ tile17 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok15, ok16⟩

private def tile18 : Cover := .split .gap 0.1875 tile12 tile17
private theorem ok18 : check ⟨0.2, 0.21016, 0.9775, 1, 0.125, 0.25⟩ tile18 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok12, ok17⟩

private def tile19 : Cover := .split .reciprocalMass 0.9775 tile11 tile18
private theorem ok19 : check ⟨0.2, 0.21016, 0.955, 1, 0.125, 0.25⟩ tile19 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok11, ok18⟩

private def tile20 : Cover := (.split .reciprocalMass 0.9775 (.split .gap 0.1875 .leaf .leaf) (.split .gap 0.1875 .leaf (.split .gap 0.21875 (.split .gap 0.20313 .leaf .leaf) .leaf)))
private theorem ok20 : check ⟨0.21016, 0.22032, 0.955, 1, 0.125, 0.25⟩ tile20 = true := by decide +kernel

private def tile21 : Cover := .split .radius 0.21016 tile19 tile20
private theorem ok21 : check ⟨0.2, 0.22032, 0.955, 1, 0.125, 0.25⟩ tile21 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok19, ok20⟩

private def tile22 : Cover := (.split .gap 0.1875 (.split .reciprocalMass 0.9775 .leaf .leaf) (.split .gap 0.21875 (.split .reciprocalMass 0.9775 .leaf .leaf) (.split .reciprocalMass 0.9775 .leaf .leaf)))
private theorem ok22 : check ⟨0.22032, 0.24063, 0.955, 1, 0.125, 0.25⟩ tile22 = true := by decide +kernel

private def tile23 : Cover := .split .radius 0.22032 tile21 tile22
private theorem ok23 : check ⟨0.2, 0.24063, 0.955, 1, 0.125, 0.25⟩ tile23 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok21, ok22⟩

private def tile24 : Cover := .split .reciprocalMass 0.955 tile10 tile23
private theorem ok24 : check ⟨0.2, 0.24063, 0.91, 1, 0.125, 0.25⟩ tile24 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok10, ok23⟩

private def tile25 : Cover := (.split .radius 0.26094 (.split .reciprocalMass 0.955 .leaf (.split .gap 0.1875 .leaf .leaf)) (.split .reciprocalMass 0.955 .leaf .leaf))
private theorem ok25 : check ⟨0.24063, 0.28125, 0.91, 1, 0.125, 0.25⟩ tile25 = true := by decide +kernel

private def tile26 : Cover := .split .radius 0.24063 tile24 tile25
private theorem ok26 : check ⟨0.2, 0.28125, 0.91, 1, 0.125, 0.25⟩ tile26 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok24, ok25⟩

private def tile27 : Cover := .split .reciprocalMass 0.91 tile3 tile26
private theorem ok27 : check ⟨0.2, 0.28125, 0.82, 1, 0.125, 0.25⟩ tile27 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok3, ok26⟩

private def tile28 : Cover := (.split .reciprocalMass 0.91 (.split .gap 0.1875 .leaf .leaf) (.split .radius 0.32188 (.split .gap 0.1875 .leaf .leaf) .leaf))
private theorem ok28 : check ⟨0.28125, 0.3625, 0.82, 1, 0.125, 0.25⟩ tile28 = true := by decide +kernel

private def tile29 : Cover := .split .radius 0.28125 tile27 tile28
private theorem ok29 : check ⟨0.2, 0.3625, 0.82, 1, 0.125, 0.25⟩ tile29 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok27, ok28⟩

private def tile30 : Cover := .split .reciprocalMass 0.82 tile2 tile29
private theorem ok30 : check ⟨0.2, 0.3625, 0.64, 1, 0.125, 0.25⟩ tile30 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok2, ok29⟩

private def tile31 : Cover := (.split .reciprocalMass 0.82 (.split .radius 0.44375 .leaf .leaf) (.split .gap 0.1875 (.split .radius 0.44375 .leaf .leaf) (.split .radius 0.44375 .leaf .leaf)))
private theorem ok31 : check ⟨0.3625, 0.525, 0.64, 1, 0.125, 0.25⟩ tile31 = true := by decide +kernel

private def tile32 : Cover := .split .radius 0.3625 tile30 tile31
private theorem ok32 : check ⟨0.2, 0.525, 0.64, 1, 0.125, 0.25⟩ tile32 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok30, ok31⟩

private def tile33 : Cover := (.split .radius 0.6875 (.split .reciprocalMass 0.82 .leaf (.split .radius 0.60625 .leaf .leaf)) (.split .reciprocalMass 0.82 .leaf (.split .radius 0.76875 .leaf (.split .reciprocalMass 0.91 .leaf (.split .radius 0.80938 .leaf .leaf)))))
private theorem ok33 : check ⟨0.525, 0.85, 0.64, 1, 0.125, 0.25⟩ tile33 = true := by decide +kernel

private def tile34 : Cover := .split .radius 0.525 tile32 tile33
private theorem ok34 : check ⟨0.2, 0.85, 0.64, 1, 0.125, 0.25⟩ tile34 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok32, ok33⟩

private def tile35 : Cover := .split .reciprocalMass 0.64 tile1 tile34
private theorem ok35 : check ⟨0.2, 0.85, 0.28, 1, 0.125, 0.25⟩ tile35 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok1, ok34⟩

private def tile36 : Cover := .split .gap 0.125 tile0 tile35
private theorem ok36 : check ⟨0.2, 0.85, 0.28, 1, 0, 0.25⟩ tile36 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok0, ok35⟩

private def tile37 : Cover := (.split .radius 0.525 .leaf (.split .reciprocalMass 0.46 .leaf (.split .radius 0.6875 .leaf .leaf)))
private theorem ok37 : check ⟨0.2, 0.85, 0.28, 0.64, 0.25, 0.375⟩ tile37 = true := by decide +kernel

private def tile38 : Cover := (.split .radius 0.525 (.split .radius 0.3625 .leaf (.split .reciprocalMass 0.73 .leaf .leaf)) .leaf)
private theorem ok38 : check ⟨0.2, 0.85, 0.64, 0.82, 0.25, 0.375⟩ tile38 = true := by decide +kernel

private def tile39 : Cover := (.split .radius 0.24063 (.split .radius 0.22032 .leaf .leaf) (.split .reciprocalMass 0.865 .leaf (.split .gap 0.3125 .leaf .leaf)))
private theorem ok39 : check ⟨0.2, 0.28125, 0.82, 0.91, 0.25, 0.375⟩ tile39 = true := by decide +kernel

private def tile40 : Cover := (.split .gap 0.3125 (.split .gap 0.28125 (.split .radius 0.22032 (.split .gap 0.26563 (.split .radius 0.21016 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)
private theorem ok40 : check ⟨0.2, 0.24063, 0.91, 0.955, 0.25, 0.375⟩ tile40 = true := by decide +kernel

private def tile41 : Cover := (.split .gap 0.3125 (.split .radius 0.22032 (.split .reciprocalMass 0.9775 .leaf (.split .gap 0.28125 (.split .radius 0.21016 (.split .reciprocalMass 0.98875 .leaf .leaf) .leaf) .leaf)) (.split .gap 0.28125 .leaf .leaf)) (.split .radius 0.22032 .leaf .leaf))
private theorem ok41 : check ⟨0.2, 0.24063, 0.955, 1, 0.25, 0.375⟩ tile41 = true := by decide +kernel

private def tile42 : Cover := .split .reciprocalMass 0.955 tile40 tile41
private theorem ok42 : check ⟨0.2, 0.24063, 0.91, 1, 0.25, 0.375⟩ tile42 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok40, ok41⟩

private def tile43 : Cover := (.split .gap 0.3125 (.split .reciprocalMass 0.955 .leaf .leaf) .leaf)
private theorem ok43 : check ⟨0.24063, 0.28125, 0.91, 1, 0.25, 0.375⟩ tile43 = true := by decide +kernel

private def tile44 : Cover := .split .radius 0.24063 tile42 tile43
private theorem ok44 : check ⟨0.2, 0.28125, 0.91, 1, 0.25, 0.375⟩ tile44 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok42, ok43⟩

private def tile45 : Cover := .split .reciprocalMass 0.91 tile39 tile44
private theorem ok45 : check ⟨0.2, 0.28125, 0.82, 1, 0.25, 0.375⟩ tile45 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok39, ok44⟩

private def tile46 : Cover := (.split .reciprocalMass 0.91 .leaf (.split .radius 0.32188 (.split .gap 0.3125 .leaf .leaf) .leaf))
private theorem ok46 : check ⟨0.28125, 0.3625, 0.82, 1, 0.25, 0.375⟩ tile46 = true := by decide +kernel

private def tile47 : Cover := .split .radius 0.28125 tile45 tile46
private theorem ok47 : check ⟨0.2, 0.3625, 0.82, 1, 0.25, 0.375⟩ tile47 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok45, ok46⟩

private def tile48 : Cover := (.split .radius 0.44375 (.split .reciprocalMass 0.91 .leaf .leaf) (.split .gap 0.3125 .leaf .leaf))
private theorem ok48 : check ⟨0.3625, 0.525, 0.82, 1, 0.25, 0.375⟩ tile48 = true := by decide +kernel

private def tile49 : Cover := .split .radius 0.3625 tile47 tile48
private theorem ok49 : check ⟨0.2, 0.525, 0.82, 1, 0.25, 0.375⟩ tile49 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok47, ok48⟩

private def tile50 : Cover := (.split .radius 0.60625 (.split .gap 0.3125 .leaf .leaf) (.split .reciprocalMass 0.91 .leaf .leaf))
private theorem ok50 : check ⟨0.525, 0.6875, 0.82, 1, 0.25, 0.375⟩ tile50 = true := by decide +kernel

private def tile51 : Cover := (.split .reciprocalMass 0.91 .leaf (.split .radius 0.76875 .leaf (.split .radius 0.80938 (.split .reciprocalMass 0.955 .leaf .leaf) (.split .reciprocalMass 0.955 .leaf (.split .reciprocalMass 0.9775 .leaf (.split .radius 0.82969 .leaf (.split .reciprocalMass 0.98875 .leaf (.split .radius 0.83985 .leaf .leaf))))))))
private theorem ok51 : check ⟨0.6875, 0.85, 0.82, 1, 0.25, 0.375⟩ tile51 = true := by decide +kernel

private def tile52 : Cover := .split .radius 0.6875 tile50 tile51
private theorem ok52 : check ⟨0.525, 0.85, 0.82, 1, 0.25, 0.375⟩ tile52 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok50, ok51⟩

private def tile53 : Cover := .split .radius 0.525 tile49 tile52
private theorem ok53 : check ⟨0.2, 0.85, 0.82, 1, 0.25, 0.375⟩ tile53 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok49, ok52⟩

private def tile54 : Cover := .split .reciprocalMass 0.82 tile38 tile53
private theorem ok54 : check ⟨0.2, 0.85, 0.64, 1, 0.25, 0.375⟩ tile54 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok38, ok53⟩

private def tile55 : Cover := .split .reciprocalMass 0.64 tile37 tile54
private theorem ok55 : check ⟨0.2, 0.85, 0.28, 1, 0.25, 0.375⟩ tile55 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok37, ok54⟩

private def tile56 : Cover := (.split .radius 0.525 .leaf (.split .reciprocalMass 0.46 .leaf .leaf))
private theorem ok56 : check ⟨0.2, 0.85, 0.28, 0.64, 0.375, 0.5⟩ tile56 = true := by decide +kernel

private def tile57 : Cover := (.split .reciprocalMass 0.82 (.split .radius 0.525 (.split .radius 0.3625 .leaf .leaf) .leaf) (.split .radius 0.525 (.split .radius 0.3625 (.split .reciprocalMass 0.91 .leaf (.split .radius 0.28125 (.split .radius 0.24063 .leaf .leaf) .leaf)) .leaf) (.split .radius 0.6875 .leaf .leaf)))
private theorem ok57 : check ⟨0.2, 0.85, 0.64, 1, 0.375, 0.5⟩ tile57 = true := by decide +kernel

private def tile58 : Cover := .split .reciprocalMass 0.64 tile56 tile57
private theorem ok58 : check ⟨0.2, 0.85, 0.28, 1, 0.375, 0.5⟩ tile58 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok56, ok57⟩

private def tile59 : Cover := .split .gap 0.375 tile55 tile58
private theorem ok59 : check ⟨0.2, 0.85, 0.28, 1, 0.25, 0.5⟩ tile59 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok55, ok58⟩

private def tile60 : Cover := .split .gap 0.25 tile36 tile59
private theorem ok60 : check ⟨0.2, 0.85, 0.28, 1, 0, 0.5⟩ tile60 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok36, ok59⟩

private def tile61 : Cover := (.split .gap 0.625 (.split .reciprocalMass 0.64 (.split .radius 0.525 .leaf .leaf) (.split .radius 0.525 (.split .reciprocalMass 0.82 .leaf (.split .radius 0.3625 .leaf .leaf)) (.split .reciprocalMass 0.82 .leaf .leaf))) (.split .reciprocalMass 0.64 (.split .radius 0.525 .leaf .leaf) (.split .radius 0.525 (.split .reciprocalMass 0.82 .leaf .leaf) .leaf)))
private theorem ok61 : check ⟨0.2, 0.85, 0.28, 1, 0.5, 0.75⟩ tile61 = true := by decide +kernel

private def tile62 : Cover := (.split .reciprocalMass 0.64 (.split .radius 0.525 (.split .radius 0.3625 .leaf .leaf) .leaf) (.split .radius 0.525 (.split .reciprocalMass 0.82 .leaf .leaf) .leaf))
private theorem ok62 : check ⟨0.2, 0.85, 0.28, 1, 0.75, 1⟩ tile62 = true := by decide +kernel

private def tile63 : Cover := .split .gap 0.75 tile61 tile62
private theorem ok63 : check ⟨0.2, 0.85, 0.28, 1, 0.5, 1⟩ tile63 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok61, ok62⟩

private def tile64 : Cover := (.split .reciprocalMass 0.64 (.split .radius 0.525 (.split .radius 0.3625 .leaf .leaf) .leaf) (.split .radius 0.525 .leaf .leaf))
private theorem ok64 : check ⟨0.2, 0.85, 0.28, 1, 1, 90⟩ tile64 = true := by decide +kernel

private def tile65 : Cover := .split .gap 1 tile63 tile64
private theorem ok65 : check ⟨0.2, 0.85, 0.28, 1, 0.5, 90⟩ tile65 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok63, ok64⟩

private def tile66 : Cover := .split .gap 0.5 tile60 tile65
private theorem ok66 : check ⟨0.2, 0.85, 0.28, 1, 0, 90⟩ tile66 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok60, ok65⟩

theorem fifth_to_seventeen_twentieths_cover {a s u : ℝ} (hf : fits ⟨0.2, 0.85, 0.28, 1, 0, 90⟩ a s u) :
    ∃ c : Box, accepts c = true ∧ fits c a s u :=
  cover_sound tile66 _ ok66 hf

namespace Outer

private def tile0 : Cover := (.split .gap 0.03125 .leaf (.split .gap 0.046875 .leaf (.split .radius 1.825 (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .radius 1.7375 .leaf .leaf)) (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) .leaf))))
private theorem ok0 : check ⟨1.65, 2, 0.11, 1, 0, 0.0625⟩ tile0 = true := by decide +kernel

private def tile1 : Cover := (.split .radius 1.825 (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .radius 1.7375 .leaf .leaf)) (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) .leaf))
private theorem ok1 : check ⟨1.65, 2, 0.11, 1, 0.0625, 0.078125⟩ tile1 = true := by decide +kernel

private def tile2 : Cover := (.split .radius 1.825 (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .radius 1.7375 .leaf .leaf)) (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) .leaf))
private theorem ok2 : check ⟨1.65, 2, 0.11, 1, 0.078125, 0.09375⟩ tile2 = true := by decide +kernel

private def tile3 : Cover := .split .gap 0.078125 tile1 tile2
private theorem ok3 : check ⟨1.65, 2, 0.11, 1, 0.0625, 0.09375⟩ tile3 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok1, ok2⟩

private def tile4 : Cover := (.split .radius 1.825 (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .radius 1.7375 (.split .reciprocalMass 0.7775 .leaf .leaf) .leaf)) (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) .leaf))
private theorem ok4 : check ⟨1.65, 2, 0.11, 1, 0.09375, 0.109375⟩ tile4 = true := by decide +kernel

private def tile5 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .reciprocalMass 0.7775 .leaf .leaf)) (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .reciprocalMass 0.7775 .leaf .leaf))) (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .reciprocalMass 0.7775 .leaf .leaf)))
private theorem ok5 : check ⟨1.65, 2, 0.11, 1, 0.109375, 0.125⟩ tile5 = true := by decide +kernel

private def tile6 : Cover := .split .gap 0.109375 tile4 tile5
private theorem ok6 : check ⟨1.65, 2, 0.11, 1, 0.09375, 0.125⟩ tile6 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok4, ok5⟩

private def tile7 : Cover := .split .gap 0.09375 tile3 tile6
private theorem ok7 : check ⟨1.65, 2, 0.11, 1, 0.0625, 0.125⟩ tile7 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok3, ok6⟩

private def tile8 : Cover := .split .gap 0.0625 tile0 tile7
private theorem ok8 : check ⟨1.65, 2, 0.11, 1, 0, 0.125⟩ tile8 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok0, ok7⟩

private def tile9 : Cover := (.split .radius 1.825 (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.7375 (.split .radius 1.69375 .leaf .leaf) .leaf))) (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.9125 .leaf .leaf))))
private theorem ok9 : check ⟨1.65, 2, 0.11, 1, 0.125, 0.140625⟩ tile9 = true := by decide +kernel

private def tile10 : Cover := (.split .reciprocalMass 0.3325 .leaf .leaf)
private theorem ok10 : check ⟨1.65, 2, 0.11, 0.555, 0.140625, 0.15625⟩ tile10 = true := by decide +kernel

private def tile11 : Cover := .leaf
private theorem ok11 : check ⟨1.65, 2, 0.555, 0.7775, 0.140625, 0.15625⟩ tile11 = true := by decide +kernel

private def tile12 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .radius 1.69375 (.split .reciprocalMass 0.88875 .leaf .leaf) (.split .reciprocalMass 0.88875 .leaf .leaf)) (.split .radius 1.78125 (.split .reciprocalMass 0.88875 .leaf .leaf) (.split .reciprocalMass 0.88875 .leaf .leaf))) (.split .reciprocalMass 0.88875 .leaf (.split .radius 1.9125 (.split .radius 1.86875 .leaf .leaf) .leaf)))
private theorem ok12 : check ⟨1.65, 2, 0.7775, 1, 0.140625, 0.15625⟩ tile12 = true := by decide +kernel

private def tile13 : Cover := .split .reciprocalMass 0.7775 tile11 tile12
private theorem ok13 : check ⟨1.65, 2, 0.555, 1, 0.140625, 0.15625⟩ tile13 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok11, ok12⟩

private def tile14 : Cover := .split .reciprocalMass 0.555 tile10 tile13
private theorem ok14 : check ⟨1.65, 2, 0.11, 1, 0.140625, 0.15625⟩ tile14 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok10, ok13⟩

private def tile15 : Cover := .split .gap 0.140625 tile9 tile14
private theorem ok15 : check ⟨1.65, 2, 0.11, 1, 0.125, 0.15625⟩ tile15 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok9, ok14⟩

private def tile16 : Cover := (.split .reciprocalMass 0.3325 .leaf .leaf)
private theorem ok16 : check ⟨1.65, 2, 0.11, 0.555, 0.15625, 0.171875⟩ tile16 = true := by decide +kernel

private def tile17 : Cover := .leaf
private theorem ok17 : check ⟨1.65, 2, 0.555, 0.7775, 0.15625, 0.171875⟩ tile17 = true := by decide +kernel

private def tile18 : Cover := .leaf
private theorem ok18 : check ⟨1.65, 2, 0.7775, 0.88875, 0.15625, 0.171875⟩ tile18 = true := by decide +kernel

private def tile19 : Cover := .leaf
private theorem ok19 : check ⟨1.65, 2, 0.88875, 0.94438, 0.15625, 0.171875⟩ tile19 = true := by decide +kernel

private def tile20 : Cover := (.split .radius 1.69375 (.split .radius 1.67188 (.split .radius 1.66094 (.split .reciprocalMass 0.97219 .leaf (.split .radius 1.65547 .leaf .leaf)) (.split .reciprocalMass 0.97219 .leaf (.split .gap 0.16406 .leaf .leaf))) (.split .gap 0.16406 .leaf (.split .reciprocalMass 0.97219 .leaf .leaf))) (.split .radius 1.71563 (.split .gap 0.16406 .leaf .leaf) .leaf))
private theorem ok20 : check ⟨1.65, 1.7375, 0.94438, 1, 0.15625, 0.171875⟩ tile20 = true := by decide +kernel

private def tile21 : Cover := (.split .radius 1.78125 .leaf .leaf)
private theorem ok21 : check ⟨1.7375, 1.825, 0.94438, 1, 0.15625, 0.171875⟩ tile21 = true := by decide +kernel

private def tile22 : Cover := .split .radius 1.7375 tile20 tile21
private theorem ok22 : check ⟨1.65, 1.825, 0.94438, 1, 0.15625, 0.171875⟩ tile22 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok20, ok21⟩

private def tile23 : Cover := (.split .radius 1.9125 .leaf .leaf)
private theorem ok23 : check ⟨1.825, 2, 0.94438, 1, 0.15625, 0.171875⟩ tile23 = true := by decide +kernel

private def tile24 : Cover := .split .radius 1.825 tile22 tile23
private theorem ok24 : check ⟨1.65, 2, 0.94438, 1, 0.15625, 0.171875⟩ tile24 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok22, ok23⟩

private def tile25 : Cover := .split .reciprocalMass 0.94438 tile19 tile24
private theorem ok25 : check ⟨1.65, 2, 0.88875, 1, 0.15625, 0.171875⟩ tile25 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok19, ok24⟩

private def tile26 : Cover := .split .reciprocalMass 0.88875 tile18 tile25
private theorem ok26 : check ⟨1.65, 2, 0.7775, 1, 0.15625, 0.171875⟩ tile26 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok18, ok25⟩

private def tile27 : Cover := .split .reciprocalMass 0.7775 tile17 tile26
private theorem ok27 : check ⟨1.65, 2, 0.555, 1, 0.15625, 0.171875⟩ tile27 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok17, ok26⟩

private def tile28 : Cover := .split .reciprocalMass 0.555 tile16 tile27
private theorem ok28 : check ⟨1.65, 2, 0.11, 1, 0.15625, 0.171875⟩ tile28 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok16, ok27⟩

private def tile29 : Cover := (.split .reciprocalMass 0.3325 .leaf .leaf)
private theorem ok29 : check ⟨1.65, 2, 0.11, 0.555, 0.171875, 0.1875⟩ tile29 = true := by decide +kernel

private def tile30 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .reciprocalMass 0.88875 .leaf (.split .radius 1.825 (.split .radius 1.7375 (.split .radius 1.69375 (.split .reciprocalMass 0.94438 .leaf (.split .radius 1.67188 (.split .radius 1.66094 .leaf .leaf) .leaf)) (.split .reciprocalMass 0.94438 .leaf .leaf)) (.split .radius 1.78125 .leaf .leaf)) (.split .radius 1.9125 .leaf .leaf))))
private theorem ok30 : check ⟨1.65, 2, 0.555, 1, 0.171875, 0.1875⟩ tile30 = true := by decide +kernel

private def tile31 : Cover := .split .reciprocalMass 0.555 tile29 tile30
private theorem ok31 : check ⟨1.65, 2, 0.11, 1, 0.171875, 0.1875⟩ tile31 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok29, ok30⟩

private def tile32 : Cover := .split .gap 0.171875 tile28 tile31
private theorem ok32 : check ⟨1.65, 2, 0.11, 1, 0.15625, 0.1875⟩ tile32 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok28, ok31⟩

private def tile33 : Cover := .split .gap 0.15625 tile15 tile32
private theorem ok33 : check ⟨1.65, 2, 0.11, 1, 0.125, 0.1875⟩ tile33 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok15, ok32⟩

private def tile34 : Cover := (.split .reciprocalMass 0.555 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf (.split .reciprocalMass 0.27688 .leaf .leaf)) .leaf) (.split .reciprocalMass 0.7775 .leaf (.split .reciprocalMass 0.88875 .leaf (.split .radius 1.825 (.split .radius 1.7375 (.split .radius 1.69375 (.split .radius 1.67188 .leaf .leaf) .leaf) .leaf) .leaf))))
private theorem ok34 : check ⟨1.65, 2, 0.11, 1, 0.1875, 0.203125⟩ tile34 = true := by decide +kernel

private def tile35 : Cover := (.split .radius 1.825 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok35 : check ⟨1.65, 2, 0.11, 0.555, 0.203125, 0.21875⟩ tile35 = true := by decide +kernel

private def tile36 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .reciprocalMass 0.88875 .leaf (.split .radius 1.825 (.split .radius 1.7375 (.split .radius 1.69375 .leaf .leaf) .leaf) .leaf)))
private theorem ok36 : check ⟨1.65, 2, 0.555, 1, 0.203125, 0.21875⟩ tile36 = true := by decide +kernel

private def tile37 : Cover := .split .reciprocalMass 0.555 tile35 tile36
private theorem ok37 : check ⟨1.65, 2, 0.11, 1, 0.203125, 0.21875⟩ tile37 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok35, ok36⟩

private def tile38 : Cover := .split .gap 0.203125 tile34 tile37
private theorem ok38 : check ⟨1.65, 2, 0.11, 1, 0.1875, 0.21875⟩ tile38 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok34, ok37⟩

private def tile39 : Cover := (.split .radius 1.825 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok39 : check ⟨1.65, 2, 0.11, 0.555, 0.21875, 0.234375⟩ tile39 = true := by decide +kernel

private def tile40 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .reciprocalMass 0.88875 .leaf (.split .radius 1.825 (.split .radius 1.7375 (.split .radius 1.69375 .leaf .leaf) .leaf) .leaf)))
private theorem ok40 : check ⟨1.65, 2, 0.555, 1, 0.21875, 0.234375⟩ tile40 = true := by decide +kernel

private def tile41 : Cover := .split .reciprocalMass 0.555 tile39 tile40
private theorem ok41 : check ⟨1.65, 2, 0.11, 1, 0.21875, 0.234375⟩ tile41 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok39, ok40⟩

private def tile42 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 .leaf .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok42 : check ⟨1.65, 2, 0.11, 0.555, 0.234375, 0.25⟩ tile42 = true := by decide +kernel

private def tile43 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .reciprocalMass 0.88875 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf)))
private theorem ok43 : check ⟨1.65, 2, 0.555, 1, 0.234375, 0.25⟩ tile43 = true := by decide +kernel

private def tile44 : Cover := .split .reciprocalMass 0.555 tile42 tile43
private theorem ok44 : check ⟨1.65, 2, 0.11, 1, 0.234375, 0.25⟩ tile44 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok42, ok43⟩

private def tile45 : Cover := .split .gap 0.234375 tile41 tile44
private theorem ok45 : check ⟨1.65, 2, 0.11, 1, 0.21875, 0.25⟩ tile45 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok41, ok44⟩

private def tile46 : Cover := .split .gap 0.21875 tile38 tile45
private theorem ok46 : check ⟨1.65, 2, 0.11, 1, 0.1875, 0.25⟩ tile46 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok38, ok45⟩

private def tile47 : Cover := .split .gap 0.1875 tile33 tile46
private theorem ok47 : check ⟨1.65, 2, 0.11, 1, 0.125, 0.25⟩ tile47 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok33, ok46⟩

private def tile48 : Cover := .split .gap 0.125 tile8 tile47
private theorem ok48 : check ⟨1.65, 2, 0.11, 1, 0, 0.25⟩ tile48 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok8, ok47⟩

private def tile49 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok49 : check ⟨1.65, 2, 0.11, 0.555, 0.25, 0.265625⟩ tile49 = true := by decide +kernel

private def tile50 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 (.split .radius 1.69375 .leaf .leaf) .leaf) .leaf))
private theorem ok50 : check ⟨1.65, 2, 0.555, 1, 0.25, 0.265625⟩ tile50 = true := by decide +kernel

private def tile51 : Cover := .split .reciprocalMass 0.555 tile49 tile50
private theorem ok51 : check ⟨1.65, 2, 0.11, 1, 0.25, 0.265625⟩ tile51 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok49, ok50⟩

private def tile52 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok52 : check ⟨1.65, 2, 0.11, 0.555, 0.265625, 0.28125⟩ tile52 = true := by decide +kernel

private def tile53 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 (.split .radius 1.69375 .leaf .leaf) .leaf) .leaf))
private theorem ok53 : check ⟨1.65, 2, 0.555, 1, 0.265625, 0.28125⟩ tile53 = true := by decide +kernel

private def tile54 : Cover := .split .reciprocalMass 0.555 tile52 tile53
private theorem ok54 : check ⟨1.65, 2, 0.11, 1, 0.265625, 0.28125⟩ tile54 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok52, ok53⟩

private def tile55 : Cover := .split .gap 0.265625 tile51 tile54
private theorem ok55 : check ⟨1.65, 2, 0.11, 1, 0.25, 0.28125⟩ tile55 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok51, ok54⟩

private def tile56 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok56 : check ⟨1.65, 2, 0.11, 0.555, 0.28125, 0.296875⟩ tile56 = true := by decide +kernel

private def tile57 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok57 : check ⟨1.65, 2, 0.555, 1, 0.28125, 0.296875⟩ tile57 = true := by decide +kernel

private def tile58 : Cover := .split .reciprocalMass 0.555 tile56 tile57
private theorem ok58 : check ⟨1.65, 2, 0.11, 1, 0.28125, 0.296875⟩ tile58 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok56, ok57⟩

private def tile59 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok59 : check ⟨1.65, 2, 0.11, 0.555, 0.296875, 0.3125⟩ tile59 = true := by decide +kernel

private def tile60 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok60 : check ⟨1.65, 2, 0.555, 1, 0.296875, 0.3125⟩ tile60 = true := by decide +kernel

private def tile61 : Cover := .split .reciprocalMass 0.555 tile59 tile60
private theorem ok61 : check ⟨1.65, 2, 0.11, 1, 0.296875, 0.3125⟩ tile61 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok59, ok60⟩

private def tile62 : Cover := .split .gap 0.296875 tile58 tile61
private theorem ok62 : check ⟨1.65, 2, 0.11, 1, 0.28125, 0.3125⟩ tile62 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok58, ok61⟩

private def tile63 : Cover := .split .gap 0.28125 tile55 tile62
private theorem ok63 : check ⟨1.65, 2, 0.11, 1, 0.25, 0.3125⟩ tile63 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok55, ok62⟩

private def tile64 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok64 : check ⟨1.65, 2, 0.11, 0.555, 0.3125, 0.328125⟩ tile64 = true := by decide +kernel

private def tile65 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok65 : check ⟨1.65, 2, 0.555, 1, 0.3125, 0.328125⟩ tile65 = true := by decide +kernel

private def tile66 : Cover := .split .reciprocalMass 0.555 tile64 tile65
private theorem ok66 : check ⟨1.65, 2, 0.11, 1, 0.3125, 0.328125⟩ tile66 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok64, ok65⟩

private def tile67 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok67 : check ⟨1.65, 2, 0.11, 0.555, 0.328125, 0.34375⟩ tile67 = true := by decide +kernel

private def tile68 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok68 : check ⟨1.65, 2, 0.555, 1, 0.328125, 0.34375⟩ tile68 = true := by decide +kernel

private def tile69 : Cover := .split .reciprocalMass 0.555 tile67 tile68
private theorem ok69 : check ⟨1.65, 2, 0.11, 1, 0.328125, 0.34375⟩ tile69 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok67, ok68⟩

private def tile70 : Cover := .split .gap 0.328125 tile66 tile69
private theorem ok70 : check ⟨1.65, 2, 0.11, 1, 0.3125, 0.34375⟩ tile70 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok66, ok69⟩

private def tile71 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok71 : check ⟨1.65, 2, 0.11, 0.555, 0.34375, 0.359375⟩ tile71 = true := by decide +kernel

private def tile72 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok72 : check ⟨1.65, 2, 0.555, 1, 0.34375, 0.359375⟩ tile72 = true := by decide +kernel

private def tile73 : Cover := .split .reciprocalMass 0.555 tile71 tile72
private theorem ok73 : check ⟨1.65, 2, 0.11, 1, 0.34375, 0.359375⟩ tile73 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok71, ok72⟩

private def tile74 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)))
private theorem ok74 : check ⟨1.65, 2, 0.11, 0.555, 0.359375, 0.375⟩ tile74 = true := by decide +kernel

private def tile75 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok75 : check ⟨1.65, 2, 0.555, 1, 0.359375, 0.375⟩ tile75 = true := by decide +kernel

private def tile76 : Cover := .split .reciprocalMass 0.555 tile74 tile75
private theorem ok76 : check ⟨1.65, 2, 0.11, 1, 0.359375, 0.375⟩ tile76 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok74, ok75⟩

private def tile77 : Cover := .split .gap 0.359375 tile73 tile76
private theorem ok77 : check ⟨1.65, 2, 0.11, 1, 0.34375, 0.375⟩ tile77 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok73, ok76⟩

private def tile78 : Cover := .split .gap 0.34375 tile70 tile77
private theorem ok78 : check ⟨1.65, 2, 0.11, 1, 0.3125, 0.375⟩ tile78 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok70, ok77⟩

private def tile79 : Cover := .split .gap 0.3125 tile63 tile78
private theorem ok79 : check ⟨1.65, 2, 0.11, 1, 0.25, 0.375⟩ tile79 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok63, ok78⟩

private def tile80 : Cover := (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) (.split .radius 1.9125 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) .leaf))
private theorem ok80 : check ⟨1.65, 2, 0.11, 0.555, 0.375, 0.390625⟩ tile80 = true := by decide +kernel

private def tile81 : Cover := (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok81 : check ⟨1.65, 2, 0.555, 1, 0.375, 0.390625⟩ tile81 = true := by decide +kernel

private def tile82 : Cover := .split .reciprocalMass 0.555 tile80 tile81
private theorem ok82 : check ⟨1.65, 2, 0.11, 1, 0.375, 0.390625⟩ tile82 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok80, ok81⟩

private def tile83 : Cover := (.split .reciprocalMass 0.555 (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf)) .leaf) (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf)))
private theorem ok83 : check ⟨1.65, 2, 0.11, 1, 0.390625, 0.40625⟩ tile83 = true := by decide +kernel

private def tile84 : Cover := .split .gap 0.390625 tile82 tile83
private theorem ok84 : check ⟨1.65, 2, 0.11, 1, 0.375, 0.40625⟩ tile84 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok82, ok83⟩

private def tile85 : Cover := (.split .reciprocalMass 0.555 (.split .radius 1.825 (.split .radius 1.7375 (.split .reciprocalMass 0.3325 (.split .reciprocalMass 0.22125 .leaf .leaf) .leaf) .leaf) .leaf) (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf)))
private theorem ok85 : check ⟨1.65, 2, 0.11, 1, 0.40625, 0.421875⟩ tile85 = true := by decide +kernel

private def tile86 : Cover := (.split .reciprocalMass 0.555 .leaf (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf)))
private theorem ok86 : check ⟨1.65, 2, 0.11, 1, 0.421875, 0.4375⟩ tile86 = true := by decide +kernel

private def tile87 : Cover := .split .gap 0.421875 tile85 tile86
private theorem ok87 : check ⟨1.65, 2, 0.11, 1, 0.40625, 0.4375⟩ tile87 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok85, ok86⟩

private def tile88 : Cover := .split .gap 0.40625 tile84 tile87
private theorem ok88 : check ⟨1.65, 2, 0.11, 1, 0.375, 0.4375⟩ tile88 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok84, ok87⟩

private def tile89 : Cover := (.split .gap 0.453125 (.split .reciprocalMass 0.555 .leaf (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))) (.split .reciprocalMass 0.555 .leaf (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))))
private theorem ok89 : check ⟨1.65, 2, 0.11, 1, 0.4375, 0.46875⟩ tile89 = true := by decide +kernel

private def tile90 : Cover := (.split .gap 0.484375 (.split .reciprocalMass 0.555 .leaf (.split .reciprocalMass 0.7775 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))) (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf)))
private theorem ok90 : check ⟨1.65, 2, 0.11, 1, 0.46875, 0.5⟩ tile90 = true := by decide +kernel

private def tile91 : Cover := .split .gap 0.46875 tile89 tile90
private theorem ok91 : check ⟨1.65, 2, 0.11, 1, 0.4375, 0.5⟩ tile91 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok89, ok90⟩

private def tile92 : Cover := .split .gap 0.4375 tile88 tile91
private theorem ok92 : check ⟨1.65, 2, 0.11, 1, 0.375, 0.5⟩ tile92 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok88, ok91⟩

private def tile93 : Cover := .split .gap 0.375 tile79 tile92
private theorem ok93 : check ⟨1.65, 2, 0.11, 1, 0.25, 0.5⟩ tile93 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok79, ok92⟩

private def tile94 : Cover := .split .gap 0.25 tile48 tile93
private theorem ok94 : check ⟨1.65, 2, 0.11, 1, 0, 0.5⟩ tile94 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok48, ok93⟩

private def tile95 : Cover := (.split .gap 0.53125 (.split .gap 0.515625 (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf)) (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))) (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf)))
private theorem ok95 : check ⟨1.65, 2, 0.11, 1, 0.5, 0.5625⟩ tile95 = true := by decide +kernel

private def tile96 : Cover := (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok96 : check ⟨1.65, 2, 0.11, 1, 0.5625, 0.625⟩ tile96 = true := by decide +kernel

private def tile97 : Cover := .split .gap 0.5625 tile95 tile96
private theorem ok97 : check ⟨1.65, 2, 0.11, 1, 0.5, 0.625⟩ tile97 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok95, ok96⟩

private def tile98 : Cover := (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok98 : check ⟨1.65, 2, 0.11, 1, 0.625, 0.75⟩ tile98 = true := by decide +kernel

private def tile99 : Cover := .split .gap 0.625 tile97 tile98
private theorem ok99 : check ⟨1.65, 2, 0.11, 1, 0.5, 0.75⟩ tile99 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok97, ok98⟩

private def tile100 : Cover := (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 (.split .radius 1.7375 .leaf .leaf) .leaf))
private theorem ok100 : check ⟨1.65, 2, 0.11, 1, 0.75, 1⟩ tile100 = true := by decide +kernel

private def tile101 : Cover := .split .gap 0.75 tile99 tile100
private theorem ok101 : check ⟨1.65, 2, 0.11, 1, 0.5, 1⟩ tile101 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok99, ok100⟩

private def tile102 : Cover := (.split .reciprocalMass 0.555 .leaf (.split .radius 1.825 .leaf .leaf))
private theorem ok102 : check ⟨1.65, 2, 0.11, 1, 1, 4⟩ tile102 = true := by decide +kernel

private def tile103 : Cover := .split .gap 1 tile101 tile102
private theorem ok103 : check ⟨1.65, 2, 0.11, 1, 0.5, 4⟩ tile103 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok101, ok102⟩

private def tile104 : Cover := .split .gap 0.5 tile94 tile103
private theorem ok104 : check ⟨1.65, 2, 0.11, 1, 0, 4⟩ tile104 = true := by change (_ && _)=true; rw [Bool.and_eq_true]; exact ⟨ok94, ok103⟩

theorem thirty_three_twentieths_to_two_cover {a s u : ℝ} (hf : fits ⟨1.65, 2, 0.11, 1, 0, 4⟩ a s u) :
    ∃ c : Box, accepts c = true ∧ fits c a s u :=
  cover_sound tile104 _ ok104 hf

end Outer

end Borcea.EndpointProfile
