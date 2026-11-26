import Borcea.SmallSupportTables

namespace Borcea.LowDegreeCover.PrunedBank12

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def energy0 : DegreeEnergyRow 12 := ⟨0,(145950/100000),by decide +kernel⟩
private def energy1 : DegreeEnergyRow 12 := ⟨(3/32),(86886069183/68719476736),by decide +kernel⟩
private def energy2 : DegreeEnergyRow 12 := ⟨(1/2),(36276036081/34359738368),by decide +kernel⟩
private def energy3 : DegreeEnergyRow 12 := ⟨(3/8),(2330939263/2147483648),by decide +kernel⟩
private def energy4 : DegreeEnergyRow 12 := ⟨(9/32),(76837061167/68719476736),by decide +kernel⟩
private def energy5 : DegreeEnergyRow 12 := ⟨(5/32),(40980860209/34359738368),by decide +kernel⟩
private def energy6 : DegreeEnergyRow 12 := ⟨(7/32),(79023953213/68719476736),by decide +kernel⟩
private def energy7 : DegreeEnergyRow 12 := ⟨(3/64),(46999137013/34359738368),by decide +kernel⟩
private def energy8 : DegreeEnergyRow 12 := ⟨(1/8),(84017216891/68719476736),by decide +kernel⟩
private def energy9 : DegreeEnergyRow 12 := ⟨(5/16),(76007045147/68719476736),by decide +kernel⟩
private def energy10 : DegreeEnergyRow 12 := ⟨(1/16),(45415453685/34359738368),by decide +kernel⟩
private def energy11 : DegreeEnergyRow 12 := ⟨(1/4),(4860710507/4294967296),by decide +kernel⟩
private def energy12 : DegreeEnergyRow 12 := ⟨(7/16),(18386514831/17179869184),by decide +kernel⟩
private def energy13 : DegreeEnergyRow 12 := ⟨(3/16),(80271055257/68719476736),by decide +kernel⟩
private def energy14 : DegreeEnergyRow 12 := ⟨(9/16),(35903369919/34359738368),by decide +kernel⟩
private def energy15 : DegreeEnergyRow 12 := ⟨(5/8),(35580681567/34359738368),by decide +kernel⟩
private def energy16 : DegreeEnergyRow 12 := ⟨(1/32),(49297403609/34359738368),by decide +kernel⟩
private def energy17 : DegreeEnergyRow 12 := ⟨(3/4),(70052879399/68719476736),by decide +kernel⟩
private def energy18 : DegreeEnergyRow 12 := ⟨(11/16),(35299767173/34359738368),by decide +kernel⟩
private def energy19 : DegreeEnergyRow 12 := ⟨(13/16),(8704851641/8589934592),by decide +kernel⟩
private def energy20 : DegreeEnergyRow 12 := ⟨(7/8),(17320309555/17179869184),by decide +kernel⟩
private def energy21 : DegreeEnergyRow 12 := ⟨(15/16),(68975735609/68719476736),by decide +kernel⟩
private def energy22 : DegreeEnergyRow 12 := ⟨(255/256),(68732922191/68719476736),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 12 := (if k<11 then (if k<5 then (if k<2 then (if k<1 then energy0 else energy1) else (if k<3 then energy2 else (if k<4 then energy3 else energy4))) else (if k<8 then (if k<6 then energy5 else (if k<7 then energy6 else energy7)) else (if k<9 then energy8 else (if k<10 then energy9 else energy10)))) else (if k<17 then (if k<14 then (if k<12 then energy11 else (if k<13 then energy12 else energy13)) else (if k<15 then energy14 else (if k<16 then energy15 else energy16))) else (if k<20 then (if k<18 then energy17 else (if k<19 then energy18 else energy19)) else (if k<21 then energy20 else (if k<22 then energy21 else energy22)))))


end Borcea.LowDegreeCover.PrunedBank12
