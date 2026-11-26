import Borcea.PrunedBank12.InputEnergy
import Borcea.PrunedBank12.InputLog
import Borcea.PrunedBank12.InputPower
import Borcea.PrunedBank12.InputPath
import Borcea.PrunedBank12.InputMass
import Borcea.PrunedBank12.InputFactor
namespace Borcea.LowDegreeCover.PrunedBank12

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def tables : SmallTables 12 := ⟨⟨energyAt,logAt,powerAt,(170761484697/68719476736),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.PrunedBank12
