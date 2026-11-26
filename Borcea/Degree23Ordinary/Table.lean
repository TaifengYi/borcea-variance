import Borcea.OrdinaryTablePhysical
import Borcea.Degree23Ordinary.Rows

namespace Borcea.LowDegreeCover.Degree23Ordinary

def table : OrdinaryTable 23 :=
  ⟨domain, by decide +kernel, by decide +kernel, rawEntry⟩

end Borcea.LowDegreeCover.Degree23Ordinary
