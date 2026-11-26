import Borcea.Degree9Ordinary.Part01
import Borcea.Degree9Ordinary.Part02
import Borcea.Degree9Ordinary.Part03
import Borcea.Degree9Ordinary.Part04
import Borcea.Degree9Ordinary.Part05
import Borcea.Degree9Ordinary.Part06
import Borcea.Degree9Ordinary.Part07
import Borcea.Degree9Ordinary.Part08
import Borcea.Degree9Ordinary.Part09
import Borcea.Degree9Ordinary.Part10
import Borcea.Degree9Ordinary.Part11
import Borcea.Degree9Ordinary.Part12
import Borcea.Degree9Ordinary.Part13
import Borcea.Degree9Ordinary.Part14
import Borcea.Degree9Ordinary.Part15

namespace Borcea.LowDegreeCover.Degree9Ordinary

open FiniteCells

def domain : Interval := ⟨(21845/32768), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 60 then rowsPart01 id else
  if id ≤ 170 then rowsPart02 id else
  if id ≤ 255 then rowsPart03 id else
  if id ≤ 315 then rowsPart04 id else
  if id ≤ 383 then rowsPart05 id else
  if id ≤ 458 then rowsPart06 id else
  if id ≤ 548 then rowsPart07 id else
  if id ≤ 618 then rowsPart08 id else
  if id ≤ 687 then rowsPart09 id else
  if id ≤ 781 then rowsPart10 id else
  if id ≤ 850 then rowsPart11 id else
  if id ≤ 947 then rowsPart12 id else
  if id ≤ 1029 then rowsPart13 id else
  if id ≤ 1113 then rowsPart14 id else
  rowsPart15 id

end Borcea.LowDegreeCover.Degree9Ordinary
