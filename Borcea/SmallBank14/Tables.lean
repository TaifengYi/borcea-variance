import Borcea.SmallBank14.InputEnergy
import Borcea.SmallBank14.InputLog
import Borcea.SmallBank14.InputPower
import Borcea.SmallBank14.InputPath
import Borcea.SmallBank14.InputMass
import Borcea.SmallBank14.InputFactor
namespace Borcea.LowDegreeCover.SmallBank14

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def tables : SmallTables 14 := ⟨⟨energyAt,logAt,powerAt,(181354638753/68719476736),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.SmallBank14
