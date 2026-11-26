import Borcea.Degree18Ordinary.Part01
import Borcea.Degree18Ordinary.Part02
import Borcea.Degree18Ordinary.Part03
import Borcea.Degree18Ordinary.Part04
import Borcea.Degree18Ordinary.Part05
import Borcea.Degree18Ordinary.Part06
import Borcea.Degree18Ordinary.Part07
import Borcea.Degree18Ordinary.Part08
import Borcea.Degree18Ordinary.Part09
import Borcea.Degree18Ordinary.Part10

namespace Borcea.LowDegreeCover.Degree18Ordinary

open FiniteCells

def domain : Interval := ⟨(6004707877191671/18014398509481984), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 73 then rowsPart01 id else
  if id ≤ 231 then rowsPart02 id else
  if id ≤ 401 then rowsPart03 id else
  if id ≤ 539 then rowsPart04 id else
  if id ≤ 701 then rowsPart05 id else
  if id ≤ 839 then rowsPart06 id else
  if id ≤ 991 then rowsPart07 id else
  if id ≤ 1175 then rowsPart08 id else
  if id ≤ 1503 then rowsPart09 id else
  rowsPart10 id

end Borcea.LowDegreeCover.Degree18Ordinary
