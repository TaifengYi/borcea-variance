import Borcea.SmallSupportTables

namespace Borcea.LowDegreeCover.PrunedBank11

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def energy0 : DegreeEnergyRow 11 := ⟨0,(143077/100000),by decide +kernel⟩
private def energy1 : DegreeEnergyRow 11 := ⟨(1/16),(46420518713/34359738368),by decide +kernel⟩
private def energy2 : DegreeEnergyRow 11 := ⟨(7/16),(36992419779/34359738368),by decide +kernel⟩
private def energy3 : DegreeEnergyRow 11 := ⟨(9/32),(77575023387/68719476736),by decide +kernel⟩
private def energy4 : DegreeEnergyRow 11 := ⟨(1/4),(78594267327/68719476736),by decide +kernel⟩
private def energy5 : DegreeEnergyRow 11 := ⟨(1/2),(72900489927/68719476736),by decide +kernel⟩
private def energy6 : DegreeEnergyRow 11 := ⟨(5/16),(76669551365/68719476736),by decide +kernel⟩
private def energy7 : DegreeEnergyRow 11 := ⟨(3/64),(48148173253/34359738368),by decide +kernel⟩
private def energy8 : DegreeEnergyRow 11 := ⟨(3/16),(40660599379/34359738368),by decide +kernel⟩
private def energy9 : DegreeEnergyRow 11 := ⟨(11/32),(75857485831/68719476736),by decide +kernel⟩
private def energy10 : DegreeEnergyRow 11 := ⟨(3/8),(18780936369/17179869184),by decide +kernel⟩
private def energy11 : DegreeEnergyRow 11 := ⟨(7/32),(79960723801/68719476736),by decide +kernel⟩
private def energy12 : DegreeEnergyRow 11 := ⟨(5/32),(5197847547/4294967296),by decide +kernel⟩
private def energy13 : DegreeEnergyRow 11 := ⟨(3/32),(44268788793/34359738368),by decide +kernel⟩
private def energy14 : DegreeEnergyRow 11 := ⟨(3/4),(70174097821/68719476736),by decide +kernel⟩
private def energy15 : DegreeEnergyRow 11 := ⟨(9/16),(36043700059/34359738368),by decide +kernel⟩
private def energy16 : DegreeEnergyRow 11 := ⟨(5/8),(71383352805/68719476736),by decide +kernel⟩
private def energy17 : DegreeEnergyRow 11 := ⟨(1/8),(85407920541/68719476736),by decide +kernel⟩
private def energy18 : DegreeEnergyRow 11 := ⟨(11/16),(2211576521/2147483648),by decide +kernel⟩
private def energy19 : DegreeEnergyRow 11 := ⟨(13/16),(34861194581/34359738368),by decide +kernel⟩
private def energy20 : DegreeEnergyRow 11 := ⟨(7/8),(69332307445/68719476736),by decide +kernel⟩
private def energy21 : DegreeEnergyRow 11 := ⟨(15/16),(68999031869/68719476736),by decide +kernel⟩
private def energy22 : DegreeEnergyRow 11 := ⟨(255/256),(68734144503/68719476736),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 11 := (if k<11 then (if k<5 then (if k<2 then (if k<1 then energy0 else energy1) else (if k<3 then energy2 else (if k<4 then energy3 else energy4))) else (if k<8 then (if k<6 then energy5 else (if k<7 then energy6 else energy7)) else (if k<9 then energy8 else (if k<10 then energy9 else energy10)))) else (if k<17 then (if k<14 then (if k<12 then energy11 else (if k<13 then energy12 else energy13)) else (if k<15 then energy14 else (if k<16 then energy15 else energy16))) else (if k<20 then (if k<18 then energy17 else (if k<19 then energy18 else energy19)) else (if k<21 then energy20 else (if k<22 then energy21 else energy22)))))


end Borcea.LowDegreeCover.PrunedBank11
