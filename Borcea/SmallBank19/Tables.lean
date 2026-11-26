import Borcea.SmallBank19.InputEnergy
import Borcea.SmallBank19.InputLog
import Borcea.SmallBank19.InputPower
import Borcea.SmallBank19.InputPath
import Borcea.SmallBank19.InputMass
import Borcea.SmallBank19.InputFactor
namespace Borcea.LowDegreeCover.SmallBank19

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def tables : SmallTables 19 := ⟨⟨energyAt,logAt,powerAt,(202340305915/68719476736),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.SmallBank19
