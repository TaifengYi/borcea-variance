import Borcea.SmallFastOrdinary

namespace Borcea.LowDegreeCover.Degree18Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async true

private def p1504 : TraceProfile := ⟨⟨11, 7, (32091/65536), (3703/16384), (8097/65536), (8567263313/10000000000), ⟨(85/32), (173/64)⟩⟩, 0, 18, 16⟩
private def pos1504 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3275805/1048576), (1194465/1048576), (115831/131072), false⟩) (.terminal ⟨(52677/16384), (1224605/1048576), (476475/524288), false⟩)) (.terminal ⟨(6206051/1048576), (1864465/1048576), (1238975/1048576), false⟩)) (.terminal ⟨(12062581/1048576), (2561331/1048576), (1430641/1048576), false⟩)) (.terminal ⟨(23775643/1048576), (1636423/524288), (1608317/1048576), false⟩))
private def neg1504 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1081339/1048576), (16131/524288), (315865/262144), true⟩) (.terminal ⟨(3003939/1048576), (551809/524288), (334613/262144), true⟩)) (.terminal ⟨(3277785/1048576), (1195099/1048576), (673659/524288), true⟩)) (.terminal ⟨(6206051/1048576), (1864465/1048576), (1425337/1048576), true⟩)) (.terminal ⟨(12062581/1048576), (2561331/1048576), (382805/262144), true⟩)) (.terminal ⟨(23775643/1048576), (1636423/524288), (831937/524288), true⟩))
private theorem checked1504 : OrdinaryEvidence p1504 ⟨(6004707877191671/18014398509481984), 45⟩ :=
  .rays pos1504 neg1504 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p1505 : TraceProfile := ⟨⟨11, 7, (32091/65536), (14683/65536), (7941/65536), (8697048238/10000000000), ⟨(43/16), (175/64)⟩⟩, 0, 18, 16⟩
private def pos1505 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3275805/1048576), (1194465/1048576), (916493/1048576), false⟩) (.terminal ⟨(212917/65536), (1235541/1048576), (476801/524288), false⟩)) (.terminal ⟨(6206051/1048576), (1864465/1048576), (4833/4096), false⟩)) (.terminal ⟨(12062581/1048576), (2561331/1048576), (714957/524288), false⟩)) (.terminal ⟨(23775643/1048576), (1636423/524288), (1607957/1048576), false⟩))
private def neg1505 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1081339/1048576), (16131/524288), (158123/131072), true⟩) (.terminal ⟨(1527187/524288), (1121077/1048576), (1341183/1048576), true⟩)) (.terminal ⟨(3277785/1048576), (1195099/1048576), (337089/262144), true⟩)) (.terminal ⟨(6206051/1048576), (1864465/1048576), (713039/524288), true⟩)) (.terminal ⟨(12062581/1048576), (2561331/1048576), (765851/524288), true⟩)) (.terminal ⟨(23775643/1048576), (1636423/524288), (1664167/1048576), true⟩))
private theorem checked1505 : OrdinaryEvidence p1505 ⟨(6004707877191671/18014398509481984), 45⟩ :=
  .rays pos1505 neg1505 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

def rowsPart10 : Nat → Option (OrdinaryRow ⟨(6004707877191671/18014398509481984), 45⟩)
  | 1504 => some ⟨p1504, checked1504⟩
  | 1505 => some ⟨p1505, checked1505⟩
  | _ => none

end Borcea.LowDegreeCover.Degree18Ordinary
