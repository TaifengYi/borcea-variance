import Borcea.PrunedBank13.InputEnergy
import Borcea.PrunedBank13.InputLog
import Borcea.PrunedBank13.InputPower
import Borcea.PrunedBank13.InputPath
import Borcea.PrunedBank13.InputMass
import Borcea.PrunedBank13.InputFactor
namespace Borcea.LowDegreeCover.PrunedBank13

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def tables : SmallTables 13 := ⟨⟨energyAt,logAt,powerAt,(176261977685/68719476736),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.PrunedBank13
