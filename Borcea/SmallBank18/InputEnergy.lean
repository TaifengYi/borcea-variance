import Borcea.SmallSupportTables

namespace Borcea.LowDegreeCover.SmallBank18

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def energy0 : DegreeEnergyRow 18 := ⟨0,(159584/100000),by decide +kernel⟩
private def energy1 : DegreeEnergyRow 18 := ⟨(1/32),(88636363729/68719476736),by decide +kernel⟩
private def energy2 : DegreeEnergyRow 18 := ⟨(1/8),(39458985089/34359738368),by decide +kernel⟩
private def energy3 : DegreeEnergyRow 18 := ⟨(3/16),(1194070767/1073741824),by decide +kernel⟩
private def energy4 : DegreeEnergyRow 18 := ⟨(1/16),(83460430497/68719476736),by decide +kernel⟩
private def energy5 : DegreeEnergyRow 18 := ⟨(5/16),(73577855681/68719476736),by decide +kernel⟩
private def energy6 : DegreeEnergyRow 18 := ⟨(1/2),(35637270179/34359738368),by decide +kernel⟩
private def energy7 : DegreeEnergyRow 18 := ⟨(1/4),(4672129437/4294967296),by decide +kernel⟩
private def energy8 : DegreeEnergyRow 18 := ⟨(3/8),(72633196527/68719476736),by decide +kernel⟩
private def energy9 : DegreeEnergyRow 18 := ⟨(5/8),(35173700503/34359738368),by decide +kernel⟩
private def energy10 : DegreeEnergyRow 18 := ⟨(3/4),(69608411849/68719476736),by decide +kernel⟩
private def energy11 : DegreeEnergyRow 18 := ⟨(13/16),(69332367669/68719476736),by decide +kernel⟩
private def energy12 : DegreeEnergyRow 18 := ⟨(7/8),(69093984397/68719476736),by decide +kernel⟩
private def energy13 : DegreeEnergyRow 18 := ⟨(127/128),(68737439225/68719476736),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 18 := (if k<7 then (if k<3 then (if k<1 then energy0 else (if k<2 then energy1 else energy2)) else (if k<5 then (if k<4 then energy3 else energy4) else (if k<6 then energy5 else energy6))) else (if k<10 then (if k<8 then energy7 else (if k<9 then energy8 else energy9)) else (if k<12 then (if k<11 then energy10 else energy11) else (if k<13 then energy12 else energy13))))


end Borcea.LowDegreeCover.SmallBank18
