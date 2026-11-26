import Borcea.Degree11Ordinary.Part01
import Borcea.Degree11Ordinary.Part02
import Borcea.Degree11Ordinary.Part03
import Borcea.Degree11Ordinary.Part04
import Borcea.Degree11Ordinary.Part05
import Borcea.Degree11Ordinary.Part06
import Borcea.Degree11Ordinary.Part07
import Borcea.Degree11Ordinary.Part08
import Borcea.Degree11Ordinary.Part09
import Borcea.Degree11Ordinary.Part10
import Borcea.Degree11Ordinary.Part11
import Borcea.Degree11Ordinary.Part12
import Borcea.Degree11Ordinary.Part13

namespace Borcea.LowDegreeCover.Degree11Ordinary

open FiniteCells

def domain : Interval := ⟨(17873/32768), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 56 then rowsPart01 id else
  if id ≤ 206 then rowsPart02 id else
  if id ≤ 342 then rowsPart03 id else
  if id ≤ 449 then rowsPart04 id else
  if id ≤ 575 then rowsPart05 id else
  if id ≤ 738 then rowsPart06 id else
  if id ≤ 897 then rowsPart07 id else
  if id ≤ 1085 then rowsPart08 id else
  if id ≤ 1237 then rowsPart09 id else
  if id ≤ 1365 then rowsPart10 id else
  if id ≤ 1617 then rowsPart11 id else
  if id ≤ 1831 then rowsPart12 id else
  rowsPart13 id

end Borcea.LowDegreeCover.Degree11Ordinary
