import Borcea.Degree7Ordinary.Part01
import Borcea.Degree7Ordinary.Part02
import Borcea.Degree7Ordinary.Part03
import Borcea.Degree7Ordinary.Part04
import Borcea.Degree7Ordinary.Part05
import Borcea.Degree7Ordinary.Part06
import Borcea.Degree7Ordinary.Part07
import Borcea.Degree7Ordinary.Part08
import Borcea.Degree7Ordinary.Part09
import Borcea.Degree7Ordinary.Part10
import Borcea.Degree7Ordinary.Part11
import Borcea.Degree7Ordinary.Part12

namespace Borcea.LowDegreeCover.Degree7Ordinary

open FiniteCells

def domain : Interval := ⟨(7720358333382661/9007199254740992), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 74 then rowsPart01 id else
  if id ≤ 162 then rowsPart02 id else
  if id ≤ 239 then rowsPart03 id else
  if id ≤ 296 then rowsPart04 id else
  if id ≤ 366 then rowsPart05 id else
  if id ≤ 437 then rowsPart06 id else
  if id ≤ 502 then rowsPart07 id else
  if id ≤ 563 then rowsPart08 id else
  if id ≤ 639 then rowsPart09 id else
  if id ≤ 718 then rowsPart10 id else
  if id ≤ 854 then rowsPart11 id else
  rowsPart12 id

end Borcea.LowDegreeCover.Degree7Ordinary
