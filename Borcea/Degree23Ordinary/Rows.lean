import Borcea.Degree23Ordinary.Part01
import Borcea.Degree23Ordinary.Part02
import Borcea.Degree23Ordinary.Part03
import Borcea.Degree23Ordinary.Part04
import Borcea.Degree23Ordinary.Part05
import Borcea.Degree23Ordinary.Part06
import Borcea.Degree23Ordinary.Part07

namespace Borcea.LowDegreeCover.Degree23Ordinary

open FiniteCells

def domain : Interval := ⟨(2137/8192), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 56 then rowsPart01 id else
  if id ≤ 178 then rowsPart02 id else
  if id ≤ 296 then rowsPart03 id else
  if id ≤ 361 then rowsPart04 id else
  if id ≤ 457 then rowsPart05 id else
  if id ≤ 566 then rowsPart06 id else
  rowsPart07 id

end Borcea.LowDegreeCover.Degree23Ordinary
