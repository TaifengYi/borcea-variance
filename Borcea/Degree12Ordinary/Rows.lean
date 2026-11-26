import Borcea.Degree12Ordinary.Part01
import Borcea.Degree12Ordinary.Part02
import Borcea.Degree12Ordinary.Part03
import Borcea.Degree12Ordinary.Part04
import Borcea.Degree12Ordinary.Part05
import Borcea.Degree12Ordinary.Part06
import Borcea.Degree12Ordinary.Part07
import Borcea.Degree12Ordinary.Part08
import Borcea.Degree12Ordinary.Part09
import Borcea.Degree12Ordinary.Part10
import Borcea.Degree12Ordinary.Part11
import Borcea.Degree12Ordinary.Part12
import Borcea.Degree12Ordinary.Part13

namespace Borcea.LowDegreeCover.Degree12Ordinary

open FiniteCells

def domain : Interval := ⟨(1/2), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 54 then rowsPart01 id else
  if id ≤ 205 then rowsPart02 id else
  if id ≤ 356 then rowsPart03 id else
  if id ≤ 488 then rowsPart04 id else
  if id ≤ 628 then rowsPart05 id else
  if id ≤ 745 then rowsPart06 id else
  if id ≤ 918 then rowsPart07 id else
  if id ≤ 1118 then rowsPart08 id else
  if id ≤ 1314 then rowsPart09 id else
  if id ≤ 1449 then rowsPart10 id else
  if id ≤ 1698 then rowsPart11 id else
  if id ≤ 1883 then rowsPart12 id else
  rowsPart13 id

end Borcea.LowDegreeCover.Degree12Ordinary
