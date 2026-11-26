import Borcea.Degree13Ordinary.Part01
import Borcea.Degree13Ordinary.Part02
import Borcea.Degree13Ordinary.Part03
import Borcea.Degree13Ordinary.Part04
import Borcea.Degree13Ordinary.Part05
import Borcea.Degree13Ordinary.Part06
import Borcea.Degree13Ordinary.Part07
import Borcea.Degree13Ordinary.Part08
import Borcea.Degree13Ordinary.Part09
import Borcea.Degree13Ordinary.Part10
import Borcea.Degree13Ordinary.Part11
import Borcea.Degree13Ordinary.Part12
import Borcea.Degree13Ordinary.Part13

namespace Borcea.LowDegreeCover.Degree13Ordinary

open FiniteCells

def domain : Interval := ⟨(8314232051335177/18014398509481984), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 59 then rowsPart01 id else
  if id ≤ 184 then rowsPart02 id else
  if id ≤ 379 then rowsPart03 id else
  if id ≤ 505 then rowsPart04 id else
  if id ≤ 700 then rowsPart05 id else
  if id ≤ 855 then rowsPart06 id else
  if id ≤ 1023 then rowsPart07 id else
  if id ≤ 1160 then rowsPart08 id else
  if id ≤ 1358 then rowsPart09 id else
  if id ≤ 1552 then rowsPart10 id else
  if id ≤ 1746 then rowsPart11 id else
  if id ≤ 1972 then rowsPart12 id else
  rowsPart13 id

end Borcea.LowDegreeCover.Degree13Ordinary
