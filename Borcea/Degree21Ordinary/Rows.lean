import Borcea.Degree21Ordinary.Part01
import Borcea.Degree21Ordinary.Part02
import Borcea.Degree21Ordinary.Part03
import Borcea.Degree21Ordinary.Part04
import Borcea.Degree21Ordinary.Part05
import Borcea.Degree21Ordinary.Part06
import Borcea.Degree21Ordinary.Part07

namespace Borcea.LowDegreeCover.Degree21Ordinary

open FiniteCells

def domain : Interval := ⟨(4681/16384), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 54 then rowsPart01 id else
  if id ≤ 197 then rowsPart02 id else
  if id ≤ 335 then rowsPart03 id else
  if id ≤ 466 then rowsPart04 id else
  if id ≤ 554 then rowsPart05 id else
  if id ≤ 693 then rowsPart06 id else
  rowsPart07 id

end Borcea.LowDegreeCover.Degree21Ordinary
