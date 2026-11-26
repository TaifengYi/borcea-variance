import Borcea.OrdinaryRowData

namespace Borcea.LowDegreeCover.Degree7Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def p855 : TraceProfile := ⟨⟨11, 7, (45383/65536), (3623/16384), (1929/16384), (8280585393/10000000000), ⟨(175/64), (89/32)⟩⟩, 0, 7, 5⟩
private def pos855 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3533131/1048576), (39805/32768), (972021/1048576), false⟩) (.terminal ⟨(1896347/524288), (1348095/1048576), (1022039/1048576), false⟩)) (.terminal ⟨(6686619/1048576), (1942671/1048576), (629457/524288), false⟩)) (.terminal ⟨(12474471/1048576), (1298269/524288), (1437839/1048576), false⟩)) (.terminal ⟨(12025087/524288), (821221/262144), (805211/524288), false⟩))
private def neg855 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(6335/4096), (228631/524288), (645343/524288), true⟩) (.terminal ⟨(2344997/1048576), (210987/262144), (659263/524288), true⟩)) (.terminal ⟨(1459461/524288), (1073513/1048576), (669175/524288), true⟩)) (.terminal ⟨(1896347/524288), (1348095/1048576), (1365511/1048576), true⟩)) (.terminal ⟨(6686619/1048576), (1942671/1048576), (1437747/1048576), true⟩)) (.terminal ⟨(12474471/1048576), (1298269/524288), (769197/524288), true⟩)) (.terminal ⟨(12025087/524288), (821221/262144), (1667045/1048576), true⟩))
private theorem checked855 : OrdinaryEvidence p855 ⟨(7720358333382661/9007199254740992), 45⟩ :=
  .rays pos855 neg855 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p856 : TraceProfile := ⟨⟨11, 7, (45383/65536), (7183/32768), (7571/65536), (8412717070/10000000000), ⟨(177/64), (45/16)⟩⟩, 0, 7, 5⟩
private def pos856 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3568309/1048576), (321037/262144), (486281/524288), false⟩) (.terminal ⟨(1896347/524288), (1348095/1048576), (508245/524288), false⟩)) (.terminal ⟨(6686619/1048576), (1942671/1048576), (1257345/1048576), false⟩)) (.terminal ⟨(12474471/1048576), (1298269/524288), (718567/524288), false⟩)) (.terminal ⟨(12025087/524288), (821221/262144), (1610065/1048576), false⟩))
private def neg856 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(6335/4096), (228631/524288), (323007/262144), true⟩) (.terminal ⟨(2344997/1048576), (210987/262144), (1319707/1048576), true⟩)) (.terminal ⟨(742955/262144), (546173/524288), (670581/524288), true⟩)) (.terminal ⟨(1896347/524288), (1348095/1048576), (1366469/1048576), true⟩)) (.terminal ⟨(6686619/1048576), (1942671/1048576), (719225/524288), true⟩)) (.terminal ⟨(12474471/1048576), (1298269/524288), (1538863/1048576), true⟩)) (.terminal ⟨(12025087/524288), (821221/262144), (1667335/1048576), true⟩))
private theorem checked856 : OrdinaryEvidence p856 ⟨(7720358333382661/9007199254740992), 45⟩ :=
  .rays pos856 neg856 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def rowsPart12 : Nat → Option (OrdinaryRow ⟨(7720358333382661/9007199254740992), 45⟩)
  | 855 => some ⟨p855, checked855⟩
  | 856 => some ⟨p856, checked856⟩
  | _ => none

end Borcea.LowDegreeCover.Degree7Ordinary
