import Borcea.SmallSupportTables

namespace Borcea.LowDegreeCover.SmallBank19

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def energy0 : DegreeEnergyRow 19 := ⟨0,(161433/100000),by decide +kernel⟩
private def energy1 : DegreeEnergyRow 19 := ⟨(1/32),(87588106519/68719476736),by decide +kernel⟩
private def energy2 : DegreeEnergyRow 19 := ⟨(1/2),(35570031663/34359738368),by decide +kernel⟩
private def energy3 : DegreeEnergyRow 19 := ⟨(1/8),(39190603683/34359738368),by decide +kernel⟩
private def energy4 : DegreeEnergyRow 19 := ⟨(3/16),(4750950659/4294967296),by decide +kernel⟩
private def energy5 : DegreeEnergyRow 19 := ⟨(1/16),(41342295413/34359738368),by decide +kernel⟩
private def energy6 : DegreeEnergyRow 19 := ⟨(1/4),(2326139399/2147483648),by decide +kernel⟩
private def energy7 : DegreeEnergyRow 19 := ⟨(5/16),(73322151527/68719476736),by decide +kernel⟩
private def energy8 : DegreeEnergyRow 19 := ⟨(3/8),(18106802819/17179869184),by decide +kernel⟩
private def energy9 : DegreeEnergyRow 19 := ⟨(3/4),(69561625791/68719476736),by decide +kernel⟩
private def energy10 : DegreeEnergyRow 19 := ⟨(5/8),(35130860391/34359738368),by decide +kernel⟩
private def energy11 : DegreeEnergyRow 19 := ⟨(7/8),(17268568367/17179869184),by decide +kernel⟩
private def energy12 : DegreeEnergyRow 19 := ⟨(13/16),(17325027563/17179869184),by decide +kernel⟩
private def energy13 : DegreeEnergyRow 19 := ⟨(63/64),(34378214119/34359738368),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 19 := (if k<7 then (if k<3 then (if k<1 then energy0 else (if k<2 then energy1 else energy2)) else (if k<5 then (if k<4 then energy3 else energy4) else (if k<6 then energy5 else energy6))) else (if k<10 then (if k<8 then energy7 else (if k<9 then energy8 else energy9)) else (if k<12 then (if k<11 then energy10 else energy11) else (if k<13 then energy12 else energy13))))


end Borcea.LowDegreeCover.SmallBank19
