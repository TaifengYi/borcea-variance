import Borcea.SmallSupportTables

namespace Borcea.LowDegreeCover.PrunedBank13

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def energy0 : DegreeEnergyRow 13 := ⟨0,(148609/100000),by decide +kernel⟩
private def energy1 : DegreeEnergyRow 13 := ⟨(3/32),(21372159749/17179869184),by decide +kernel⟩
private def energy2 : DegreeEnergyRow 13 := ⟨(7/16),(73174783741/68719476736),by decide +kernel⟩
private def energy3 : DegreeEnergyRow 13 := ⟨(3/8),(74138473365/68719476736),by decide +kernel⟩
private def energy4 : DegreeEnergyRow 13 := ⟨(1/32),(48148352437/34359738368),by decide +kernel⟩
private def energy5 : DegreeEnergyRow 13 := ⟨(1/2),(72257257131/68719476736),by decide +kernel⟩
private def energy6 : DegreeEnergyRow 13 := ⟨(1/8),(41420233825/34359738368),by decide +kernel⟩
private def energy7 : DegreeEnergyRow 13 := ⟨(1/16),(22282507023/17179869184),by decide +kernel⟩
private def energy8 : DegreeEnergyRow 13 := ⟨(5/32),(40471543145/34359738368),by decide +kernel⟩
private def energy9 : DegreeEnergyRow 13 := ⟨(3/16),(79382472295/68719476736),by decide +kernel⟩
private def energy10 : DegreeEnergyRow 13 := ⟨(5/16),(37723231481/34359738368),by decide +kernel⟩
private def energy11 : DegreeEnergyRow 13 := ⟨(1/4),(77075068777/68719476736),by decide +kernel⟩
private def energy12 : DegreeEnergyRow 13 := ⟨(7/32),(39115650589/34359738368),by decide +kernel⟩
private def energy13 : DegreeEnergyRow 13 := ⟨(3/4),(17487577491/17179869184),by decide +kernel⟩
private def energy14 : DegreeEnergyRow 13 := ⟨(5/8),(8871690715/8589934592),by decide +kernel⟩
private def energy15 : DegreeEnergyRow 13 := ⟨(11/16),(70454914531/68719476736),by decide +kernel⟩
private def energy16 : DegreeEnergyRow 13 := ⟨(9/16),(35784629031/34359738368),by decide +kernel⟩
private def energy17 : DegreeEnergyRow 13 := ⟨(7/8),(69238025799/68719476736),by decide +kernel⟩
private def energy18 : DegreeEnergyRow 13 := ⟨(13/16),(69568094945/68719476736),by decide +kernel⟩
private def energy19 : DegreeEnergyRow 13 := ⟨(15/16),(68956023389/68719476736),by decide +kernel⟩
private def energy20 : DegreeEnergyRow 13 := ⟨(255/256),(34365943963/34359738368),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 13 := (if k<10 then (if k<5 then (if k<2 then (if k<1 then energy0 else energy1) else (if k<3 then energy2 else (if k<4 then energy3 else energy4))) else (if k<7 then (if k<6 then energy5 else energy6) else (if k<8 then energy7 else (if k<9 then energy8 else energy9)))) else (if k<15 then (if k<12 then (if k<11 then energy10 else energy11) else (if k<13 then energy12 else (if k<14 then energy13 else energy14))) else (if k<18 then (if k<16 then energy15 else (if k<17 then energy16 else energy17)) else (if k<19 then energy18 else (if k<20 then energy19 else energy20)))))


end Borcea.LowDegreeCover.PrunedBank13
