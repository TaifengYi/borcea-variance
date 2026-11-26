import Borcea.SmallSupportTables

namespace Borcea.LowDegreeCover.SmallBank14

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def energy0 : DegreeEnergyRow 14 := ⟨0,(151085/100000),by decide +kernel⟩
private def energy1 : DegreeEnergyRow 14 := ⟨(1/8),(81831825443/68719476736),by decide +kernel⟩
private def energy2 : DegreeEnergyRow 14 := ⟨(1/32),(94326902865/68719476736),by decide +kernel⟩
private def energy3 : DegreeEnergyRow 14 := ⟨(1/16),(87672131567/68719476736),by decide +kernel⟩
private def energy4 : DegreeEnergyRow 14 := ⟨(1/2),(18001139633/17179869184),by decide +kernel⟩
private def energy5 : DegreeEnergyRow 14 := ⟨(7/16),(9107068441/8589934592),by decide +kernel⟩
private def energy6 : DegreeEnergyRow 14 := ⟨(3/32),(84290841693/68719476736),by decide +kernel⟩
private def energy7 : DegreeEnergyRow 14 := ⟨(5/16),(74965963947/68719476736),by decide +kernel⟩
private def energy8 : DegreeEnergyRow 14 := ⟨(5/32),(80069971323/68719476736),by decide +kernel⟩
private def energy9 : DegreeEnergyRow 14 := ⟨(3/16),(19655207439/17179869184),by decide +kernel⟩
private def energy10 : DegreeEnergyRow 14 := ⟨(3/8),(36875701089/34359738368),by decide +kernel⟩
private def energy11 : DegreeEnergyRow 14 := ⟨(1/4),(76478240775/68719476736),by decide +kernel⟩
private def energy12 : DegreeEnergyRow 14 := ⟨(1/64),(101239675697/68719476736),by decide +kernel⟩
private def energy13 : DegreeEnergyRow 14 := ⟨(5/8),(35406261111/34359738368),by decide +kernel⟩
private def energy14 : DegreeEnergyRow 14 := ⟨(11/16),(70330954689/68719476736),by decide +kernel⟩
private def energy15 : DegreeEnergyRow 14 := ⟨(9/16),(35682851127/34359738368),by decide +kernel⟩
private def energy16 : DegreeEnergyRow 14 := ⟨(3/4),(34931196653/34359738368),by decide +kernel⟩
private def energy17 : DegreeEnergyRow 14 := ⟨(7/8),(34600493291/34359738368),by decide +kernel⟩
private def energy18 : DegreeEnergyRow 14 := ⟨(13/16),(1086054365/1073741824),by decide +kernel⟩
private def energy19 : DegreeEnergyRow 14 := ⟨(15/16),(68939127201/68719476736),by decide +kernel⟩
private def energy20 : DegreeEnergyRow 14 := ⟨(127/128),(2148205355/2147483648),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 14 := (if k<10 then (if k<5 then (if k<2 then (if k<1 then energy0 else energy1) else (if k<3 then energy2 else (if k<4 then energy3 else energy4))) else (if k<7 then (if k<6 then energy5 else energy6) else (if k<8 then energy7 else (if k<9 then energy8 else energy9)))) else (if k<15 then (if k<12 then (if k<11 then energy10 else energy11) else (if k<13 then energy12 else (if k<14 then energy13 else energy14))) else (if k<18 then (if k<16 then energy15 else (if k<17 then energy16 else energy17)) else (if k<19 then energy18 else (if k<20 then energy19 else energy20)))))


end Borcea.LowDegreeCover.SmallBank14
