import Borcea.Degree15Ordinary.Part01
import Borcea.Degree15Ordinary.Part02
import Borcea.Degree15Ordinary.Part03
import Borcea.Degree15Ordinary.Part04
import Borcea.Degree15Ordinary.Part05
import Borcea.Degree15Ordinary.Part06
import Borcea.Degree15Ordinary.Part07
import Borcea.Degree15Ordinary.Part08
import Borcea.Degree15Ordinary.Part09
import Borcea.Degree15Ordinary.Part10
import Borcea.Degree15Ordinary.Part11
import Borcea.Degree15Ordinary.Part12

namespace Borcea.LowDegreeCover.Degree15Ordinary

open FiniteCells

def domain : Interval := ⟨(13107/32768), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 54 then rowsPart01 id else
  if id ≤ 181 then rowsPart02 id else
  if id ≤ 411 then rowsPart03 id else
  if id ≤ 513 then rowsPart04 id else
  if id ≤ 681 then rowsPart05 id else
  if id ≤ 871 then rowsPart06 id else
  if id ≤ 1049 then rowsPart07 id else
  if id ≤ 1201 then rowsPart08 id else
  if id ≤ 1332 then rowsPart09 id else
  if id ≤ 1523 then rowsPart10 id else
  if id ≤ 1910 then rowsPart11 id else
  rowsPart12 id

end Borcea.LowDegreeCover.Degree15Ordinary
