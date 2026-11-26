import Borcea.SmallSupportTables

namespace Borcea.LowDegreeCover.SmallBank20

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def energy0 : DegreeEnergyRow 20 := ⟨0,(163195/100000),by decide +kernel⟩
private def energy1 : DegreeEnergyRow 20 := ⟨(1/32),(86644675031/68719476736),by decide +kernel⟩
private def energy2 : DegreeEnergyRow 20 := ⟨(3/8),(36120912275/34359738368),by decide +kernel⟩
private def energy3 : DegreeEnergyRow 20 := ⟨(1/2),(35509516999/34359738368),by decide +kernel⟩
private def energy4 : DegreeEnergyRow 20 := ⟨(1/16),(40993167561/34359738368),by decide +kernel⟩
private def energy5 : DegreeEnergyRow 20 := ⟨(1/4),(74150611567/68719476736),by decide +kernel⟩
private def energy6 : DegreeEnergyRow 20 := ⟨(1/8),(77898120835/68719476736),by decide +kernel⟩
private def energy7 : DegreeEnergyRow 20 := ⟨(5/16),(18273004447/17179869184),by decide +kernel⟩
private def energy8 : DegreeEnergyRow 20 := ⟨(3/16),(37825211927/34359738368),by decide +kernel⟩
private def energy9 : DegreeEnergyRow 20 := ⟨(5/8),(70184608581/68719476736),by decide +kernel⟩
private def energy10 : DegreeEnergyRow 20 := ⟨(3/4),(69519518339/68719476736),by decide +kernel⟩
private def energy11 : DegreeEnergyRow 20 := ⟨(7/8),(539504169/536870912),by decide +kernel⟩
private def energy12 : DegreeEnergyRow 20 := ⟨(63/64),(68754580663/68719476736),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 20 := (if k<6 then (if k<3 then (if k<1 then energy0 else (if k<2 then energy1 else energy2)) else (if k<4 then energy3 else (if k<5 then energy4 else energy5))) else (if k<9 then (if k<7 then energy6 else (if k<8 then energy7 else energy8)) else (if k<11 then (if k<10 then energy9 else energy10) else (if k<12 then energy11 else energy12))))


end Borcea.LowDegreeCover.SmallBank20
