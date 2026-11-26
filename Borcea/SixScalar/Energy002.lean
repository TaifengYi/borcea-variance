import Borcea.LowDegreeGeneralTables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def energy64 : DegreeEnergyRow 6 := ⟨(3/64),(123717/100000),by decide +kernel⟩
def energy65 : DegreeEnergyRow 6 := ⟨(5/64),(123717/100000),by decide +kernel⟩
def energy66 : DegreeEnergyRow 6 := ⟨(7/64),(123717/100000),by decide +kernel⟩
def energy67 : DegreeEnergyRow 6 := ⟨(9/64),(123717/100000),by decide +kernel⟩

end Borcea.LowDegreeCover.SixScalar
