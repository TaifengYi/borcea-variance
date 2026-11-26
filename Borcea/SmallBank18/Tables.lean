import Borcea.SmallBank18.InputEnergy
import Borcea.SmallBank18.InputLog
import Borcea.SmallBank18.InputPower
import Borcea.SmallBank18.InputPath
import Borcea.SmallBank18.InputMass
import Borcea.SmallBank18.InputFactor
namespace Borcea.LowDegreeCover.SmallBank18

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def tables : SmallTables 18 := ⟨⟨energyAt,logAt,powerAt,(198624834761/68719476736),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.SmallBank18
