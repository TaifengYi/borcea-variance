import Borcea.Degree10Ordinary.Part01
import Borcea.Degree10Ordinary.Part02
import Borcea.Degree10Ordinary.Part03
import Borcea.Degree10Ordinary.Part04
import Borcea.Degree10Ordinary.Part05
import Borcea.Degree10Ordinary.Part06
import Borcea.Degree10Ordinary.Part07
import Borcea.Degree10Ordinary.Part08
import Borcea.Degree10Ordinary.Part09
import Borcea.Degree10Ordinary.Part10
import Borcea.Degree10Ordinary.Part11
import Borcea.Degree10Ordinary.Part12
import Borcea.Degree10Ordinary.Part13
import Borcea.Degree10Ordinary.Part14
import Borcea.Degree10Ordinary.Part15
import Borcea.Degree10Ordinary.Part16
import Borcea.Degree10Ordinary.Part17

namespace Borcea.LowDegreeCover.Degree10Ordinary

open FiniteCells

def domain : Interval := ⟨(5404237089472517/9007199254740992), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 55 then rowsPart01 id else
  if id ≤ 169 then rowsPart02 id else
  if id ≤ 259 then rowsPart03 id else
  if id ≤ 323 then rowsPart04 id else
  if id ≤ 396 then rowsPart05 id else
  if id ≤ 459 then rowsPart06 id else
  if id ≤ 543 then rowsPart07 id else
  if id ≤ 620 then rowsPart08 id else
  if id ≤ 705 then rowsPart09 id else
  if id ≤ 787 then rowsPart10 id else
  if id ≤ 859 then rowsPart11 id else
  if id ≤ 931 then rowsPart12 id else
  if id ≤ 1030 then rowsPart13 id else
  if id ≤ 1134 then rowsPart14 id else
  if id ≤ 1208 then rowsPart15 id else
  if id ≤ 1265 then rowsPart16 id else
  rowsPart17 id

end Borcea.LowDegreeCover.Degree10Ordinary
