import Borcea.OrdinaryTablePhysical
import Borcea.Degree16Ordinary.Rows

namespace Borcea.LowDegreeCover.Degree16Ordinary

def table : OrdinaryTable 16 :=
  ⟨domain, by decide +kernel, by decide +kernel, rawEntry⟩

end Borcea.LowDegreeCover.Degree16Ordinary
