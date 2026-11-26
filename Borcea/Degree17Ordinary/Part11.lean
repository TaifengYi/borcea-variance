import Borcea.SmallFastOrdinary

namespace Borcea.LowDegreeCover.Degree17Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async true

private def p1640 : TraceProfile := ⟨⟨11, 7, (16527/32768), (1893/8192), (1063/8192), (8188949341/10000000000), ⟨(165/64), (21/8)⟩⟩, 0, 17, 15⟩
private def pos1640 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1644261/524288), (18727/16384), (952725/1048576), false⟩) (.terminal ⟨(824265/262144), (1201247/1048576), (477439/524288), false⟩)) (.terminal ⟨(778005/131072), (466875/262144), (622077/524288), false⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (1432787/1048576), false⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (804663/524288), false⟩))
private def neg1640 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(550789/524288), (25853/524288), (1260561/1048576), true⟩) (.terminal ⟨(2865807/1048576), (1054257/1048576), (1331063/1048576), true⟩)) (.terminal ⟨(824265/262144), (1201247/1048576), (1345321/1048576), true⟩)) (.terminal ⟨(778005/131072), (466875/262144), (1423885/1048576), true⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (765119/524288), true⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (6497/4096), true⟩))
private theorem checked1640 : OrdinaryEvidence p1640 ⟨(11565/32768), 45⟩ :=
  .rays pos1640 neg1640 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p1641 : TraceProfile := ⟨⟨11, 7, (11805/16384), (5547/32768), (4169/32768), (8096900448/10000000000), ⟨(167/64), (85/32)⟩⟩, 0, 17, 15⟩
private def pos1641 : OrdinaryRays.Certificate := (.terminal ⟨(227833/65536), (326635/262144), (1019303/1048576), false⟩)
private def neg1641 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(92551/262144), (-272927/262144), (1224555/1048576), true⟩) (.terminal ⟨(45997/65536), (-92805/262144), (1244183/1048576), true⟩)) (.terminal ⟨(458207/262144), (292777/524288), (1293947/1048576), true⟩)) (.terminal ⟨(68165/32768), (192015/262144), (1307605/1048576), true⟩)) (.terminal ⟨(824265/262144), (1201247/1048576), (21037/16384), true⟩)) (.terminal ⟨(778005/131072), (466875/262144), (712315/524288), true⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (1530723/1048576), true⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (831763/524288), true⟩))
private theorem checked1641 : OrdinaryEvidence p1641 ⟨(11565/32768), 45⟩ :=
  .rays pos1641 neg1641 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p1642 : TraceProfile := ⟨⟨11, 7, (11805/16384), (2737/16384), (8097/65536), (8274376214/10000000000), ⟨(85/32), (173/64)⟩⟩, 0, 17, 15⟩
private def pos1642 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(411885/131072), (1200617/1048576), (233081/262144), false⟩) (.terminal ⟨(3701087/1048576), (661229/524288), (510209/524288), false⟩)) (.terminal ⟨(778005/131072), (466875/262144), (1239917/1048576), false⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (715491/524288), false⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (804215/524288), false⟩))
private def neg1642 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(92551/262144), (-272927/262144), (153413/131072), true⟩) (.terminal ⟨(45997/65536), (-92805/262144), (311671/262144), true⟩)) (.terminal ⟨(458207/262144), (292777/524288), (1295927/1048576), true⟩)) (.terminal ⟨(1127865/524288), (200813/262144), (656125/524288), true⟩)) (.terminal ⟨(824265/262144), (1201247/1048576), (1347929/1048576), true⟩)) (.terminal ⟨(778005/131072), (466875/262144), (89109/65536), true⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (1531447/1048576), true⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (831983/524288), true⟩))
private theorem checked1642 : OrdinaryEvidence p1642 ⟨(11565/32768), 45⟩ :=
  .rays pos1642 neg1642 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p1643 : TraceProfile := ⟨⟨11, 7, (11805/16384), (2713/16384), (7941/65536), (8410220916/10000000000), ⟨(43/16), (175/64)⟩⟩, 0, 17, 15⟩
private def pos1643 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(411885/131072), (1200617/1048576), (230637/262144), false⟩) (.terminal ⟨(3739975/1048576), (666709/524288), (255361/262144), false⟩)) (.terminal ⟨(778005/131072), (466875/262144), (619099/524288), false⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (89391/65536), false⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (804035/524288), false⟩))
private def neg1643 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(92551/262144), (-272927/262144), (1229117/1048576), true⟩) (.terminal ⟨(45997/65536), (-92805/262144), (1248335/1048576), true⟩)) (.terminal ⟨(458207/262144), (292777/524288), (1297237/1048576), true⟩)) (.terminal ⟨(1152701/524288), (206523/262144), (1315295/1048576), true⟩)) (.terminal ⟨(824265/262144), (1201247/1048576), (337241/262144), true⟩)) (.terminal ⟨(778005/131072), (466875/262144), (356621/262144), true⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (1531929/1048576), true⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (1664259/1048576), true⟩))
private theorem checked1643 : OrdinaryEvidence p1643 ⟨(11565/32768), 45⟩ :=
  .rays pos1643 neg1643 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p1644 : TraceProfile := ⟨⟨11, 7, (11805/16384), (10711/65536), (1929/16384), (8610710564/10000000000), ⟨(175/64), (89/32)⟩⟩, 0, 17, 15⟩
private def pos1644 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(411885/131072), (1200617/1048576), (906605/1048576), false⟩) (.split (.terminal ⟨(1899027/524288), (168697/131072), (511465/524288), false⟩) (.terminal ⟨(594945/131072), (1586205/1048576), (568285/524288), false⟩))) (.terminal ⟨(778005/131072), (466875/262144), (1235591/1048576), false⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (1429163/1048576), false⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (803765/524288), false⟩))
private def neg1644 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(92551/262144), (-272927/262144), (615903/524288), true⟩) (.terminal ⟨(45997/65536), (-92805/262144), (625393/524288), true⟩)) (.terminal ⟨(458207/262144), (292777/524288), (649593/524288), true⟩)) (.terminal ⟨(1189195/524288), (858775/1048576), (1319729/1048576), true⟩)) (.terminal ⟨(824265/262144), (1201247/1048576), (337627/262144), true⟩)) (.terminal ⟨(778005/131072), (466875/262144), (1427589/1048576), true⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (766325/524288), true⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (832349/524288), true⟩))
private theorem checked1644 : OrdinaryEvidence p1644 ⟨(11565/32768), 45⟩ :=
  .rays pos1644 neg1644 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p1645 : TraceProfile := ⟨⟨11, 7, (11805/16384), (10619/65536), (7571/65536), (8742292624/10000000000), ⟨(177/64), (45/16)⟩⟩, 0, 17, 15⟩
private def pos1645 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(411885/131072), (1200617/1048576), (55935/65536), false⟩) (.split (.terminal ⟨(1918413/524288), (680113/524288), (511961/524288), false⟩) (.terminal ⟨(594945/131072), (1586205/1048576), (1133661/1048576), false⟩))) (.terminal ⟨(778005/131072), (466875/262144), (1233835/1048576), false⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (89277/65536), false⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (1607169/1048576), false⟩))
private def neg1645 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(92551/262144), (-272927/262144), (308395/262144), true⟩) (.terminal ⟨(45997/65536), (-92805/262144), (1252405/1048576), true⟩)) (.terminal ⟨(458207/262144), (292777/524288), (325119/262144), true⟩)) (.terminal ⟨(1213767/524288), (220055/262144), (661327/524288), true⟩)) (.terminal ⟨(824265/262144), (1201247/1048576), (1351531/1048576), true⟩)) (.terminal ⟨(778005/131072), (466875/262144), (1428323/1048576), true⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (766565/524288), true⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (832495/524288), true⟩))
private theorem checked1645 : OrdinaryEvidence p1645 ⟨(11565/32768), 45⟩ :=
  .rays pos1645 neg1645 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p1646 : TraceProfile := ⟨⟨11, 7, (16527/32768), (7505/32768), (4169/32768), (8323219622/10000000000), ⟨(167/64), (85/32)⟩⟩, 0, 17, 15⟩
private def pos1646 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(411885/131072), (1200617/1048576), (472963/524288), false⟩) (.split (.terminal ⟨(3323879/1048576), (604871/524288), (953381/1048576), false⟩) (.terminal ⟨(594945/131072), (1586205/1048576), (1147779/1048576), false⟩))) (.terminal ⟨(778005/131072), (466875/262144), (621235/524288), false⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (1432067/1048576), false⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (201121/131072), false⟩))
private def neg1646 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(550789/524288), (25853/524288), (631053/524288), true⟩) (.terminal ⟨(2915199/1048576), (1072175/1048576), (666925/524288), true⟩)) (.terminal ⟨(824265/262144), (1201247/1048576), (21037/16384), true⟩)) (.terminal ⟨(778005/131072), (466875/262144), (712315/524288), true⟩)) (.terminal ⟨(754875/65536), (2562671/1048576), (1530723/1048576), true⟩)) (.terminal ⟨(23785919/1048576), (3273299/1048576), (831763/524288), true⟩))
private theorem checked1646 : OrdinaryEvidence p1646 ⟨(11565/32768), 45⟩ :=
  .rays pos1646 neg1646 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

def rowsPart11 : Nat → Option (OrdinaryRow ⟨(11565/32768), 45⟩)
  | 1640 => some ⟨p1640, checked1640⟩
  | 1641 => some ⟨p1641, checked1641⟩
  | 1642 => some ⟨p1642, checked1642⟩
  | 1643 => some ⟨p1643, checked1643⟩
  | 1644 => some ⟨p1644, checked1644⟩
  | 1645 => some ⟨p1645, checked1645⟩
  | 1646 => some ⟨p1646, checked1646⟩
  | _ => none

end Borcea.LowDegreeCover.Degree17Ordinary
