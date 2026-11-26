import Borcea.CentroidCriticalPhysical
import Borcea.CriticalRayBox

namespace Borcea.FiniteExclusions.CriticalCover
open BorceaVariance CriticalRayCertificate

abbrev RayBank := ℕ → Option {w : Witness // w.valid=true}

abbrev MixedLocalFloor {m : ℕ} (F : Floor) (z : Fin (m+1)→ℂ) (a : ℝ) : Prop :=
  ∀ (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
  (∀ j,1≤‖(a:ℂ)-ζ j‖) → ∀ b : Box,
    b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) →
    ‖mean (reciprocalFamily a ζ)‖≤1 → (F b:ℝ)≤(mean (reciprocalFamily a ζ)).re

private def isSecondary (r : Row) : Bool := decide (exponent r=41/25)

private def useRow (b : Box) (r : Row) : Bool :=
  decide (exponent r=(if isSecondary r then 41/25 else 11/7) ∧
    r.A≤b.al ∧ b.ah≤r.B ∧ r.B≤4)

private def withRow (bank : RayBank) (T : Bool → ℚ) (J : ℚ) (b : Box) (id : ℕ) (lower : ℚ) : ℚ :=
  match bank id with
  | none => lower
  | some ⟨w,_⟩ =>
    if useRow b w.row then max lower (w.row.boxFloor b (T (isSecondary w.row)) J) else lower

/-- Candidate identifiers can be indexed by the mark interval. Each row is applied only
when its continuous certificate covers the whole box. -/
def mixedFloor (base : Floor) (bank : RayBank) (pick : Box → List ℕ) (T : Bool → ℚ)
    (J : Box → ℚ) (b : Box) : ℚ :=
  (pick b).foldr (withRow bank T (J b) b) (base b)

/-- A signed-floor checker may combine primary and secondary critical rows with
any physical ordinary log cap and band-specific upper moment budgets. -/
theorem mixedFloor_local {m : ℕ} (hm : 0<m) (hM : m≤299) (z : Fin (m+1) → ℂ)
    (a : ℝ) (ha : 0≤a) (c : ℂ) (hz : ∑ j,z j=0)
    (cost : ∑ j,‖z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (base : Floor) (hbase : MixedLocalFloor base z a)
    (bank : RayBank) (pick : Box → List ℕ) (T : Bool → ℚ) (J : Box → ℚ)
    (hT : ∀ sec, criticalBudget1710 sec m ((∑ j,‖z j‖^2)/((m:ℝ)+1)) ≤ T sec)
    (hJ : ∀ (ζ : Fin m → ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
      (∀ j,1≤‖(a:ℂ)-ζ j‖) → ∀ b : Box,
      b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) →
      (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ)≤J b) :
    MixedLocalFloor (mixedFloor base bank pick T J) z a := by
  intro ζ hζ hf b hb hr
  have one (id : ℕ) (v : ℚ) (hv : (v:ℝ)≤(mean (reciprocalFamily a ζ)).re) :
      (withRow bank T (J b) b id v:ℝ)≤(mean (reciprocalFamily a ζ)).re := by
    unfold withRow
    split
    · exact hv
    · rename_i w hw _
      split
      · rename_i ok
        obtain ⟨ht,hal,hah,hR⟩ := of_decide_eq_true ok
        rw [Rat.cast_max]
        exact max_le hv (w.boxFloor_sound hw hm hM b ht hal hah hR a ha z c hz cost ζ hζ hf hb
          (hT _) (hJ ζ hζ hf b hb))
      · exact hv
  unfold mixedFloor
  induction pick b with
  | nil => exact hbase ζ hζ hf b hb hr
  | cons id rest ih => exact one id _ ih

end Borcea.FiniteExclusions.CriticalCover
