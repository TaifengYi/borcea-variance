import Borcea.Degree5Local.Part01
import Borcea.Degree5Local.Part02
import Borcea.Degree5Local.Part03
import Borcea.Degree5Local.Part04
import Borcea.Degree5Local.Part05
import Borcea.Degree5Local.Part06
import Borcea.Degree5Local.Part07

namespace Borcea.LowDegreeCover.Degree5Local

open FiniteCells

def domain : Interval := ⟨1, 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 67 then rowsPart01 id else
  if id ≤ 135 then rowsPart02 id else
  if id ≤ 211 then rowsPart03 id else
  if id ≤ 291 then rowsPart04 id else
  if id ≤ 361 then rowsPart05 id else
  if id ≤ 433 then rowsPart06 id else
  rowsPart07 id

end Borcea.LowDegreeCover.Degree5Local
