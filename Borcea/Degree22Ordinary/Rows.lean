import Borcea.Degree22Ordinary.Part01
import Borcea.Degree22Ordinary.Part02
import Borcea.Degree22Ordinary.Part03
import Borcea.Degree22Ordinary.Part04
import Borcea.Degree22Ordinary.Part05
import Borcea.Degree22Ordinary.Part06

namespace Borcea.LowDegreeCover.Degree22Ordinary

open FiniteCells

def domain : Interval := ⟨(17873/65536), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 56 then rowsPart01 id else
  if id ≤ 198 then rowsPart02 id else
  if id ≤ 324 then rowsPart03 id else
  if id ≤ 451 then rowsPart04 id else
  if id ≤ 565 then rowsPart05 id else
  rowsPart06 id

end Borcea.LowDegreeCover.Degree22Ordinary
