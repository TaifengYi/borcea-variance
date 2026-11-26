import Borcea.Degree19Ordinary.Part01
import Borcea.Degree19Ordinary.Part02
import Borcea.Degree19Ordinary.Part03
import Borcea.Degree19Ordinary.Part04
import Borcea.Degree19Ordinary.Part05
import Borcea.Degree19Ordinary.Part06
import Borcea.Degree19Ordinary.Part07
import Borcea.Degree19Ordinary.Part08

namespace Borcea.LowDegreeCover.Degree19Ordinary

open FiniteCells

def domain : Interval := ⟨(5688598284206089/18014398509481984), 45⟩

def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=
  if id ≤ 70 then rowsPart01 id else
  if id ≤ 232 then rowsPart02 id else
  if id ≤ 403 then rowsPart03 id else
  if id ≤ 530 then rowsPart04 id else
  if id ≤ 697 then rowsPart05 id else
  if id ≤ 836 then rowsPart06 id else
  if id ≤ 1061 then rowsPart07 id else
  rowsPart08 id

end Borcea.LowDegreeCover.Degree19Ordinary
