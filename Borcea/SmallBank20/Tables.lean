import Borcea.SmallBank20.InputEnergy
import Borcea.SmallBank20.InputLog
import Borcea.SmallBank20.InputPower
import Borcea.SmallBank20.InputPath
import Borcea.SmallBank20.InputMass
import Borcea.SmallBank20.InputFactor
namespace Borcea.LowDegreeCover.SmallBank20

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def tables : SmallTables 20 := ⟨⟨energyAt,logAt,powerAt,(102932577133/34359738368),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.SmallBank20
