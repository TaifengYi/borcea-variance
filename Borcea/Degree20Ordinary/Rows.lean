import Borcea.Degree20Ordinary.Part01
import Borcea.Degree20Ordinary.Part02
import Borcea.Degree20Ordinary.Part03
import Borcea.Degree20Ordinary.Part04
import Borcea.Degree20Ordinary.Part05
import Borcea.Degree20Ordinary.Part06
import Borcea.Degree20Ordinary.Part07
import Borcea.Degree20Ordinary.Part08

namespace Borcea.LowDegreeCover.Degree20Ordinary

open FiniteCells

def domain : Interval := ⟨(4915/16384), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 55 then rowsPart01 id else
  if id ≤ 207 then rowsPart02 id else
  if id ≤ 362 then rowsPart03 id else
  if id ≤ 481 then rowsPart04 id else
  if id ≤ 599 then rowsPart05 id else
  if id ≤ 801 then rowsPart06 id else
  if id ≤ 1044 then rowsPart07 id else
  rowsPart08 id

end Borcea.LowDegreeCover.Degree20Ordinary
