import Borcea.Degree5Local.Rows
import Borcea.OrdinaryProfilePhysical

namespace Borcea.LowDegreeCover

open FiniteCells FiniteExclusions.OrdinaryAngular

def OrdinaryRow.certified {domain : Interval} (row : OrdinaryRow domain) :
    OrdinaryCertifiedEntry domain :=
  ⟨row.p, by
    cases row.checked with
    | rays pos neg hell hL hd h2 hp hn =>
      exact row.p.of_rays domain pos neg hell hL hd h2 hp hn
    | angular cover h => exact row.p.of_angular domain cover h⟩

namespace Degree5Local

def usable (row : OrdinaryCertifiedEntry domain) : Bool :=
  let p := row.p
  decide (p.others=3 ∧ p.budget=5 ∧ p.num=11 ∧ p.den=7 ∧ p.ell=0 ∧ 0≤p.d ∧ 0≤p.k ∧ 0≤p.L)

def entry (id : Nat) : Option (OrdinaryCertifiedEntry domain) :=
  ((rawEntry id).map OrdinaryRow.certified).filter usable

def ordinary (id : Nat) : Option OrdinaryBound :=
  (entry id).map (fun row => row.p.raw)

end Degree5Local
end Borcea.LowDegreeCover
