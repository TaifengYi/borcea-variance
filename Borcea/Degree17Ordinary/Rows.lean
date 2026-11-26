import Borcea.Degree17Ordinary.Part01
import Borcea.Degree17Ordinary.Part02
import Borcea.Degree17Ordinary.Part03
import Borcea.Degree17Ordinary.Part04
import Borcea.Degree17Ordinary.Part05
import Borcea.Degree17Ordinary.Part06
import Borcea.Degree17Ordinary.Part07
import Borcea.Degree17Ordinary.Part08
import Borcea.Degree17Ordinary.Part09
import Borcea.Degree17Ordinary.Part10

namespace Borcea.LowDegreeCover.Degree17Ordinary

open FiniteCells

def domain : Interval := ⟨(11565/32768), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 74 then rowsPart01 id else
  if id ≤ 231 then rowsPart02 id else
  if id ≤ 420 then rowsPart03 id else
  if id ≤ 572 then rowsPart04 id else
  if id ≤ 720 then rowsPart05 id else
  if id ≤ 922 then rowsPart06 id else
  if id ≤ 1080 then rowsPart07 id else
  if id ≤ 1185 then rowsPart08 id else
  if id ≤ 1427 then rowsPart09 id else
  rowsPart10 id

end Borcea.LowDegreeCover.Degree17Ordinary
