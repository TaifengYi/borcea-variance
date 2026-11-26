import Borcea.PrunedBank11.InputEnergy
import Borcea.PrunedBank11.InputLog
import Borcea.PrunedBank11.InputPower
import Borcea.PrunedBank11.InputPath
import Borcea.PrunedBank11.InputMass
import Borcea.PrunedBank11.InputFactor
namespace Borcea.LowDegreeCover.PrunedBank11

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def tables : SmallTables 11 := ⟨⟨energyAt,logAt,powerAt,(10298881775/4294967296),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.PrunedBank11
