import Borcea.Degree8Ordinary.Part01
import Borcea.Degree8Ordinary.Part02
import Borcea.Degree8Ordinary.Part03
import Borcea.Degree8Ordinary.Part04
import Borcea.Degree8Ordinary.Part05
import Borcea.Degree8Ordinary.Part06
import Borcea.Degree8Ordinary.Part07
import Borcea.Degree8Ordinary.Part08
import Borcea.Degree8Ordinary.Part09
import Borcea.Degree8Ordinary.Part10
import Borcea.Degree8Ordinary.Part11
import Borcea.Degree8Ordinary.Part12

namespace Borcea.LowDegreeCover.Degree8Ordinary

open FiniteCells

def domain : Interval := ⟨(3/4), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 80 then rowsPart01 id else
  if id ≤ 170 then rowsPart02 id else
  if id ≤ 255 then rowsPart03 id else
  if id ≤ 312 then rowsPart04 id else
  if id ≤ 385 then rowsPart05 id else
  if id ≤ 461 then rowsPart06 id else
  if id ≤ 536 then rowsPart07 id else
  if id ≤ 612 then rowsPart08 id else
  if id ≤ 702 then rowsPart09 id else
  if id ≤ 819 then rowsPart10 id else
  if id ≤ 912 then rowsPart11 id else
  rowsPart12 id

end Borcea.LowDegreeCover.Degree8Ordinary
