import Borcea.Degree6Ordinary.Part01
import Borcea.Degree6Ordinary.Part02
import Borcea.Degree6Ordinary.Part03
import Borcea.Degree6Ordinary.Part04
import Borcea.Degree6Ordinary.Part05
import Borcea.Degree6Ordinary.Part06
import Borcea.Degree6Ordinary.Part07
import Borcea.Degree6Ordinary.Part08

namespace Borcea.LowDegreeCover.Degree6Ordinary

open FiniteCells

def domain : Interval := ⟨1, 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 86 then rowsPart01 id else
  if id ≤ 164 then rowsPart02 id else
  if id ≤ 224 then rowsPart03 id else
  if id ≤ 305 then rowsPart04 id else
  if id ≤ 382 then rowsPart05 id else
  if id ≤ 458 then rowsPart06 id else
  if id ≤ 539 then rowsPart07 id else
  rowsPart08 id

end Borcea.LowDegreeCover.Degree6Ordinary
