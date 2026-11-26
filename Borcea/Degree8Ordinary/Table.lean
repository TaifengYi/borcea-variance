import Borcea.OrdinaryTablePhysical
import Borcea.Degree8Ordinary.Rows

namespace Borcea.LowDegreeCover.Degree8Ordinary

def table : OrdinaryTable 8 :=
  ⟨domain, by decide +kernel, by decide +kernel, rawEntry⟩

end Borcea.LowDegreeCover.Degree8Ordinary
