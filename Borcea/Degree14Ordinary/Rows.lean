import Borcea.Degree14Ordinary.Part01
import Borcea.Degree14Ordinary.Part02
import Borcea.Degree14Ordinary.Part03
import Borcea.Degree14Ordinary.Part04
import Borcea.Degree14Ordinary.Part05
import Borcea.Degree14Ordinary.Part06
import Borcea.Degree14Ordinary.Part07
import Borcea.Degree14Ordinary.Part08
import Borcea.Degree14Ordinary.Part09
import Borcea.Degree14Ordinary.Part10
import Borcea.Degree14Ordinary.Part11
import Borcea.Degree14Ordinary.Part12
import Borcea.Degree14Ordinary.Part13

namespace Borcea.LowDegreeCover.Degree14Ordinary

open FiniteCells

def domain : Interval := ⟨(14043/32768), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 49 then rowsPart01 id else
  if id ≤ 199 then rowsPart02 id else
  if id ≤ 391 then rowsPart03 id else
  if id ≤ 503 then rowsPart04 id else
  if id ≤ 661 then rowsPart05 id else
  if id ≤ 870 then rowsPart06 id else
  if id ≤ 1038 then rowsPart07 id else
  if id ≤ 1215 then rowsPart08 id else
  if id ≤ 1371 then rowsPart09 id else
  if id ≤ 1533 then rowsPart10 id else
  if id ≤ 1877 then rowsPart11 id else
  if id ≤ 2017 then rowsPart12 id else
  rowsPart13 id

end Borcea.LowDegreeCover.Degree14Ordinary
