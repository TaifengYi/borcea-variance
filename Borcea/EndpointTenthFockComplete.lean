import Borcea.EndpointTenthFockDisk
import Borcea.EndpointTenthFockGridSound
import Borcea.EndpointTenthFockCover

namespace Borcea

/-- The marked radius is strictly larger than one tenth for every degree from 300. -/
theorem EndpointViolation.tenth_radius_gt_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    1/10<a := by
  apply v.tenth_radius_gt_from300_of_fock_replay _ hm ζ hζ
  intro X I xl xu il iu w
  exact TenthFockCells.exclude_of_covered TenthFockCells.tenthFockCovered
    ⟨by simpa using xl, by simpa using xu⟩
    ⟨by simpa using il, by simpa using iu⟩ w

end Borcea
