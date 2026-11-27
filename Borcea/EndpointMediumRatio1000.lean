import Borcea.EndpointMediumReceiptSound
import Borcea.EndpointMediumBand1000
import Borcea.EndpointMediumBand2000

namespace Borcea
open BorceaVariance MediumShape

/-- The intermediate real-drift branch on the full middle annulus. -/
theorem EndpointViolation.medium_ratio_from1000 {m : ℕ} (hm : 1000≤m) (hmU : m≤3500)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (hA : a≤9/4)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) : False := by
  have go (d : FiniteCells.Interval) (hd : d.Contains (m:ℝ))
      (r : Receipt ⟨⟨19/50,9/4⟩,⟨0,1⟩,⟨1/6,7/20⟩,d,⟨0,1⟩⟩) : False := by
    apply exclude_window (by omega) v ζ hζ hA _ _ _ _ hd _ _ r
    · constructor <;> push_cast <;> linarith only [ha,hA]
    · push_cast;linarith only [hlo]
    · push_cast;exact hhi
  by_cases low : m≤2000
  · exact go _ (by constructor <;> simp only [Rat.cast_ofNat] <;> exact_mod_cast (by omega : _)) Band1000.covered
  exact go _ (by constructor <;> simp only [Rat.cast_ofNat] <;> exact_mod_cast (by omega : _)) Band2000.covered

end Borcea

#print axioms Borcea.EndpointViolation.medium_ratio_from1000
