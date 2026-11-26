import Borcea.Degree16Ordinary.Part01
import Borcea.Degree16Ordinary.Part02
import Borcea.Degree16Ordinary.Part03
import Borcea.Degree16Ordinary.Part04
import Borcea.Degree16Ordinary.Part05
import Borcea.Degree16Ordinary.Part06
import Borcea.Degree16Ordinary.Part07
import Borcea.Degree16Ordinary.Part08
import Borcea.Degree16Ordinary.Part09
import Borcea.Degree16Ordinary.Part10
import Borcea.Degree16Ordinary.Part11
import Borcea.Degree16Ordinary.Part12

namespace Borcea.LowDegreeCover.Degree16Ordinary

open FiniteCells

def domain : Interval := ⟨(3/8), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 57 then rowsPart01 id else
  if id ≤ 205 then rowsPart02 id else
  if id ≤ 421 then rowsPart03 id else
  if id ≤ 530 then rowsPart04 id else
  if id ≤ 700 then rowsPart05 id else
  if id ≤ 885 then rowsPart06 id else
  if id ≤ 1035 then rowsPart07 id else
  if id ≤ 1187 then rowsPart08 id else
  if id ≤ 1297 then rowsPart09 id else
  if id ≤ 1472 then rowsPart10 id else
  if id ≤ 1801 then rowsPart11 id else
  rowsPart12 id

end Borcea.LowDegreeCover.Degree16Ordinary
