import Borcea.CentroidCriticalTable

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def band61Range : Range := ⟨61,63,47,7/2,20775/10000⟩

def band61High : Band := ⟨60,62,10721/10000,41054/10000⟩

private def band61HighPart1 : Tree := centroidTree%
  "67210737"
private theorem band61HighPart1_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart4 : Tree := centroidTree%
  "0 110485 118057 114381 118057 116245 0 117157 117609 118057 134335785 a s 134335337 134335337 a 134335785 134335785 a s a s 116703 134334885 134334885 a s 67225567 0 a 0 0"
  "a s a 134335337 0 a 0 0 a s 0 a s a 134335785 r r 115057 r s a s a s a"
private theorem band61HighPart4_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart8 : Tree := centroidTree%
  "0 2 2 2 2 6 2 6 a 2 6 6 6 134342389 a 134342389 r 134342591 134342591 a 134342591 r s 122199 r a s a r s a s"
  "a s a"
private theorem band61HighPart8_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart8 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart10 : Tree := centroidTree%
  "2"
private theorem band61HighPart10_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart10 ⟨⟨0,7/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart13 : Tree := centroidTree%
  "2"
private theorem band61HighPart13_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart13 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart15 : Tree := centroidTree%
  "2 2 6 a 6 6 a s s 6 6 a 6 6 a s 6 0 a 6 0 a s s a"
private theorem band61HighPart15_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart15 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart18 : Tree := centroidTree%
  "2 6 134342995 134343397 s 134342795 134342995 134342995 a s 134343197 134343081 a 134343195 134343055 a s s a a 2 134343763 a 134343991 134343719 a s 134343489 134343213 a 134343443 134343163"
  "a s a s 134342861 r a"
private theorem band61HighPart18_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart18 ⟨⟨21/64,7/16⟩,⟨1/4,3/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart19 : Tree := centroidTree%
  "6 6 2 134344181 a s 134344413 134344141 a 134344375 134344101 a s s a 134343949 134343675 a 134343907 134343631 a s 134343397 134343115 a 134343349 134343065 a s a 134343865 134343587"
  "a 134343825 134343543 a s 134343303 134343015 a 134343257 134342967 a s a s 134342711 r a"
private theorem band61HighPart19_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart19 ⟨⟨21/64,7/16⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart17 : Tree := .split .s band61HighPart18 band61HighPart19
private theorem band61HighPart17_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart17 ⟨⟨21/64,7/16⟩,⟨1/4,3/8⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart18_ok,band61HighPart19_ok⟩

private def band61HighPart20 : Tree := centroidTree%
  "122147"
private theorem band61HighPart20_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart20 ⟨⟨21/64,7/16⟩,⟨3/8,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart16 : Tree := .split .r band61HighPart17 band61HighPart20
private theorem band61HighPart16_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart16 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart17_ok,band61HighPart20_ok⟩

private def band61HighPart14 : Tree := .split .r band61HighPart15 band61HighPart16
private theorem band61HighPart14_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart14 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart15_ok,band61HighPart16_ok⟩

private def band61HighPart12 : Tree := .split .a band61HighPart13 band61HighPart14
private theorem band61HighPart12_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart12 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart13_ok,band61HighPart14_ok⟩

private def band61HighPart22 : Tree := centroidTree%
  "2 2 2 6 0 2 6 a r s a 2 134344873 a r s a 2 2 0 2 6 a r s 0 2 6 a r 0 6"
  "0 a r s s 0 6 6 a r 0 6 6 a r s 0 6 0 a r 0 s s a 135262037 135262115 s 134344807 134344757 s 135654959"
  "136179515 136179541 136179567 124545 r s s a s a 121683 r r a s"
private theorem band61HighPart22_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart22 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart24 : Tree := centroidTree%
  "6 6 a 6 0 a s 1 s 0 a"
private theorem band61HighPart24_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart24 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart26 : Tree := centroidTree%
  "134344937 134344905 s 134344693 134344539 a 134344755 134344503 a s s 134344337 134344063 a 134344301 134344023 a s 134344263 134343983 a 134344227 134343943 a s s a 134343783 134343499 a 134343741 134343453"
  "a s 134343699 134343409 a 134343657 134343365 a s s 134343209 134342917 a 134343163 134342869 a s 134343117 0 a 134343153 s s a 134342559 r a 121839 r"
private theorem band61HighPart26_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart26 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart27 : Tree := centroidTree%
  "134344743 134344469 a 134344711 134344433 a s 134344189 134343905 a 134344151 134343865 a s a 134344679 134344399 a 134344593 134344461 s 134344277 a s 134344115 134343825 a 0 s a s 134342407"
  "r 121683 r 134343615 134343321 a 134343573 134343277 a s 134343107 134343061 s a 134343513 134343179 a 134343213 134342879 a s 134343015 134342969 s a s 134339411 r a"
private theorem band61HighPart27_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart27 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart25 : Tree := .split .s band61HighPart26 band61HighPart27
private theorem band61HighPart25_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart25 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart26_ok,band61HighPart27_ok⟩

private def band61HighPart23 : Tree := .split .r band61HighPart24 band61HighPart25
private theorem band61HighPart23_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart23 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart24_ok,band61HighPart25_ok⟩

private def band61HighPart21 : Tree := .split .a band61HighPart22 band61HighPart23
private theorem band61HighPart21_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart21 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart22_ok,band61HighPart23_ok⟩

private def band61HighPart11 : Tree := .split .s band61HighPart12 band61HighPart21
private theorem band61HighPart11_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart12_ok,band61HighPart21_ok⟩

private def band61HighPart9 : Tree := .split .a band61HighPart10 band61HighPart11
private theorem band61HighPart9_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart9 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart10_ok,band61HighPart11_ok⟩

private def band61HighPart7 : Tree := .split .s band61HighPart8 band61HighPart9
private theorem band61HighPart7_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart7 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart8_ok,band61HighPart9_ok⟩

private def band61HighPart28 : Tree := centroidTree%
  "114875 0 114197 0 134331595 a s a s"
private theorem band61HighPart28_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart28 ⟨⟨0,7/16⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart6 : Tree := .split .r band61HighPart7 band61HighPart28
private theorem band61HighPart6_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart7_ok,band61HighPart28_ok⟩

private def band61HighPart32 : Tree := centroidTree%
  "121543 119823 1 0 a 120689 121543 121117 121331 121543 134339271 a 134339271 r s 134339059 134339059 a 134339059 r 134339271 134339271 a 134339271 r s a s a s 120689 120903"
  "134338845 134338845 a s 134338631 134338845 s a 134339059 134339271 s 0 a s s 120257 120041 0 s a 120473 0 a 134338417 s 0 a s 0 0 a 0"
  "s s a 134339271 r a 134339271 r r 114711 r s a"
private theorem band61HighPart32_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart32 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart37 : Tree := centroidTree%
  "122389 6 6 a s 6 0 a 1 s a"
private theorem band61HighPart37_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart37 ⟨⟨7/16,35/64⟩,⟨0,1/4⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart40 : Tree := centroidTree%
  "122389 6 122807 123223 123015 123223 123119 6 6 a 134340951 r s 134340951 r a s a s a s"
private theorem band61HighPart40_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart40 ⟨⟨7/16,63/128⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart43 : Tree := centroidTree%
  "122389 121967 122389 122179 134339907 a 134340117 134340117 a s a s a"
private theorem band61HighPart43_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart43 ⟨⟨63/128,35/64⟩,⟨1/4,5/16⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart45 : Tree := centroidTree%
  "122807 123015 6 6 a 6 6 a s s s 122807 122911 134340743 134340743 a s 134340847 134340847 a 134340951 s s s a 122599 122703 122807 134340535 a s 122703"
  "134340431 a 134340535 s a s 134340639 134340639 a 134340743 s 134340743 a 134340951 134340951 a s s a 134340951 r"
private theorem band61HighPart45_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart45 ⟨⟨63/128,133/256⟩,⟨1/4,5/16⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart46 : Tree := centroidTree%
  "122493 134340327 s 134340327 a 134340535 0 a s 0 0 a 0 s a 134340743 0 a 0 0 a s 0 a s 134340951 r"
private theorem band61HighPart46_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart46 ⟨⟨133/256,35/64⟩,⟨1/4,5/16⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart44 : Tree := .split .a band61HighPart45 band61HighPart46
private theorem band61HighPart44_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart44 ⟨⟨63/128,35/64⟩,⟨1/4,5/16⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart45_ok,band61HighPart46_ok⟩

private def band61HighPart42 : Tree := .split .s band61HighPart43 band61HighPart44
private theorem band61HighPart42_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart42 ⟨⟨63/128,35/64⟩,⟨1/4,5/16⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart43_ok,band61HighPart44_ok⟩

private def band61HighPart47 : Tree := centroidTree%
  "134340951"
private theorem band61HighPart47_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart47 ⟨⟨63/128,35/64⟩,⟨5/16,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart41 : Tree := .split .r band61HighPart42 band61HighPart47
private theorem band61HighPart41_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart41 ⟨⟨63/128,35/64⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart42_ok,band61HighPart47_ok⟩

private def band61HighPart39 : Tree := .split .a band61HighPart40 band61HighPart41
private theorem band61HighPart39_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart39 ⟨⟨7/16,35/64⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart40_ok,band61HighPart41_ok⟩

private def band61HighPart48 : Tree := centroidTree%
  "134340201"
private theorem band61HighPart48_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart48 ⟨⟨7/16,35/64⟩,⟨3/8,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart38 : Tree := .split .r band61HighPart39 band61HighPart48
private theorem band61HighPart38_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart38 ⟨⟨7/16,35/64⟩,⟨1/4,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart39_ok,band61HighPart48_ok⟩

private def band61HighPart36 : Tree := .split .r band61HighPart37 band61HighPart38
private theorem band61HighPart36_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart36 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart37_ok,band61HighPart38_ok⟩

private def band61HighPart49 : Tree := centroidTree%
  "114545"
private theorem band61HighPart49_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart49 ⟨⟨7/16,35/64⟩,⟨1/2,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart35 : Tree := .split .r band61HighPart36 band61HighPart49
private theorem band61HighPart35_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart35 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart36_ok,band61HighPart49_ok⟩

private def band61HighPart52 : Tree := centroidTree%
  "6 6 a 6 0 a s 0 a"
private theorem band61HighPart52_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart52 ⟨⟨7/16,35/64⟩,⟨0,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart58 : Tree := centroidTree%
  "123637 6 6 134341777 a s 123739 134341571 s 6 6 a 6 6 a s a 134341777 6 6 a 6 6 a s a s a 134341777 r s"
private theorem band61HighPart58_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart58 ⟨⟨7/16,119/256⟩,⟨1/4,5/16⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart61 : Tree := centroidTree%
  "123431 123533 6 6 a s 6 6 a 6 6 a s a s 6 6 a 6 6 a s 6 6 a 6 6 a s a 6 6"
  "a 6 6 a s 6 6 a 6 6 a s a s s"
private theorem band61HighPart61_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart61 ⟨⟨119/256,245/512⟩,⟨1/4,9/32⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart62 : Tree := centroidTree%
  "6 6 a 6 6 a s 6 6 a 6 6 a s a 6 6 a 6 6 a s 6 6 a 6 6 a s a s 6"
  "6 a 6 6 a s 134341571 a 134341673 134341777 s 134341777 a s s"
private theorem band61HighPart62_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart62 ⟨⟨245/512,63/128⟩,⟨1/4,9/32⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart60 : Tree := .split .a band61HighPart61 band61HighPart62
private theorem band61HighPart60_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart60 ⟨⟨119/256,63/128⟩,⟨1/4,9/32⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart61_ok,band61HighPart62_ok⟩

private def band61HighPart63 : Tree := centroidTree%
  "134341777"
private theorem band61HighPart63_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart63 ⟨⟨119/256,63/128⟩,⟨9/32,5/16⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart59 : Tree := .split .r band61HighPart60 band61HighPart63
private theorem band61HighPart59_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart59 ⟨⟨119/256,63/128⟩,⟨1/4,5/16⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart60_ok,band61HighPart63_ok⟩

private def band61HighPart57 : Tree := .split .a band61HighPart58 band61HighPart59
private theorem band61HighPart57_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart57 ⟨⟨7/16,63/128⟩,⟨1/4,5/16⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart58_ok,band61HighPart59_ok⟩

private def band61HighPart64 : Tree := centroidTree%
  "134341981 134341981 a 134342185 134342185 a s 134342389 134342389 a 134342591 134342591 a s s 134341981 134341879 134341981 s a 134342185 134342083 134342185 s a s 134342389 134342389 a 134342591 134342591 a"
  "s s a 134342591 r 6 6 a 134341981 s 134341879 134341981 s a 134342083 134342185 s 134342185 a s 134342389 134342343 a 134342457 134342315 a s s 134341981 134341981 a 134342185"
  "134342087 a s 134342201 134342057 a 134342171 0 a s s a 134342591 r a"
private theorem band61HighPart64_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart64 ⟨⟨7/16,63/128⟩,⟨1/4,5/16⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart56 : Tree := .split .s band61HighPart57 band61HighPart64
private theorem band61HighPart56_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart56 ⟨⟨7/16,63/128⟩,⟨1/4,5/16⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart57_ok,band61HighPart64_ok⟩

private def band61HighPart65 : Tree := centroidTree%
  "134342591"
private theorem band61HighPart65_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart65 ⟨⟨7/16,63/128⟩,⟨5/16,3/8⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart55 : Tree := .split .r band61HighPart56 band61HighPart65
private theorem band61HighPart55_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart55 ⟨⟨7/16,63/128⟩,⟨1/4,3/8⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart56_ok,band61HighPart65_ok⟩

private def band61HighPart67 : Tree := centroidTree%
  "6 6 a 134341159 s 134341159 a 134341365 134341365 a s 134341571 134341571 a 134341777 0 a s s 134341159 0 a 134341365 0 a s 0 0 a 0 s s"
  "a 134341777 r 134341159 134341159 a 134341365 134341355 a s 134341515 134341481 s s 134341159 134341261 s 134341225 s a a 134341975 134341833 a 134341945 134341801 a s 134341961 134341929 s s"
  "134341737 134341703 s 134341671 s a 134341447 134341157 a 134341381 134341087 a s a s"
private theorem band61HighPart67_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart67 ⟨⟨63/128,35/64⟩,⟨1/4,5/16⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart68 : Tree := centroidTree%
  "134342407"
private theorem band61HighPart68_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart68 ⟨⟨63/128,35/64⟩,⟨5/16,3/8⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart66 : Tree := .split .r band61HighPart67 band61HighPart68
private theorem band61HighPart66_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart66 ⟨⟨63/128,35/64⟩,⟨1/4,3/8⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart67_ok,band61HighPart68_ok⟩

private def band61HighPart54 : Tree := .split .a band61HighPart55 band61HighPart66
private theorem band61HighPart54_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart54 ⟨⟨7/16,35/64⟩,⟨1/4,3/8⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart55_ok,band61HighPart66_ok⟩

private def band61HighPart69 : Tree := centroidTree%
  "134340047"
private theorem band61HighPart69_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart69 ⟨⟨7/16,35/64⟩,⟨3/8,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart53 : Tree := .split .r band61HighPart54 band61HighPart69
private theorem band61HighPart53_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart53 ⟨⟨7/16,35/64⟩,⟨1/4,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart54_ok,band61HighPart69_ok⟩

private def band61HighPart51 : Tree := .split .r band61HighPart52 band61HighPart53
private theorem band61HighPart51_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart51 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart52_ok,band61HighPart53_ok⟩

private def band61HighPart70 : Tree := centroidTree%
  "114381"
private theorem band61HighPart70_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart70 ⟨⟨7/16,35/64⟩,⟨1/2,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart50 : Tree := .split .r band61HighPart51 band61HighPart70
private theorem band61HighPart50_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart50 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart51_ok,band61HighPart70_ok⟩

private def band61HighPart34 : Tree := .split .s band61HighPart35 band61HighPart50
private theorem band61HighPart34_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart34 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart35_ok,band61HighPart50_ok⟩

private def band61HighPart74 : Tree := centroidTree%
  "0 0 a"
private theorem band61HighPart74_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart74 ⟨⟨35/64,21/32⟩,⟨0,1/4⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart77 : Tree := centroidTree%
  "121967 134340117 s 121755 134339695 s 134340117 s a 121755 134339483 a 134339695 134339695 a s 134339907 134339907 a 134340117 134340117 a s s a 134339483 134339483 a 134339695 134339695 a s"
  "134339483 134339695 s a 134339907 134340117 s 134340117 a s a 134340327 134340327 a 134340535 134340535 a s 134340327 134340535 s a 134340951 134340791 a s 134340535 0 a 134340501 0 a"
  "s a s 134340951 r"
private theorem band61HighPart77_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart77 ⟨⟨35/64,77/128⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart78 : Tree := centroidTree%
  "134339695 0 a 0 0 a s 0 a 0 0 a s 134340471 r"
private theorem band61HighPart78_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart78 ⟨⟨77/128,21/32⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart76 : Tree := .split .a band61HighPart77 band61HighPart78
private theorem band61HighPart76_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart76 ⟨⟨35/64,21/32⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart77_ok,band61HighPart78_ok⟩

private def band61HighPart79 : Tree := centroidTree%
  "134340201"
private theorem band61HighPart79_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart79 ⟨⟨35/64,21/32⟩,⟨3/8,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart75 : Tree := .split .r band61HighPart76 band61HighPart79
private theorem band61HighPart75_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart75 ⟨⟨35/64,21/32⟩,⟨1/4,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart76_ok,band61HighPart79_ok⟩

private def band61HighPart73 : Tree := .split .r band61HighPart74 band61HighPart75
private theorem band61HighPart73_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart73 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart74_ok,band61HighPart75_ok⟩

private def band61HighPart80 : Tree := centroidTree%
  "114545"
private theorem band61HighPart80_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart80 ⟨⟨35/64,21/32⟩,⟨1/2,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart72 : Tree := .split .r band61HighPart73 band61HighPart80
private theorem band61HighPart72_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart72 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart73_ok,band61HighPart80_ok⟩

private def band61HighPart81 : Tree := centroidTree%
  "0 134341007 134340717 a 134340935 0 a s 0 a 0 0 a 0 s 0 a s 134341297 r 134339833 134339533 a 134339859 s 134339347 a 134339777 134339171 a s a"
  "134340047 r r 114381 r"
private theorem band61HighPart81_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart81 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart71 : Tree := .split .s band61HighPart72 band61HighPart81
private theorem band61HighPart71_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart71 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart72_ok,band61HighPart81_ok⟩

private def band61HighPart33 : Tree := .split .a band61HighPart34 band61HighPart71
private theorem band61HighPart33_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart33 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart34_ok,band61HighPart71_ok⟩

private def band61HighPart31 : Tree := .split .s band61HighPart32 band61HighPart33
private theorem band61HighPart31_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart31 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart32_ok,band61HighPart33_ok⟩

private def band61HighPart86 : Tree := centroidTree%
  "0"
private theorem band61HighPart86_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart86 ⟨⟨21/32,49/64⟩,⟨0,1/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart89 : Tree := centroidTree%
  "118945 119385 0 0 a s 0 a s 134337551 r 118503 118945 134336673 a s 134337113 134337113 a 134337551 134337551 a s s 118503 134336231 a 134336673 134336673 a s 134337113"
  "134337113 a 134337551 134337481 a s s a a"
private theorem band61HighPart89_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart89 ⟨⟨21/32,49/64⟩,⟨1/4,3/8⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart90 : Tree := centroidTree%
  "134337985 134337985 a 134338417 134338417 a s 134338845 134338845 a 134339097 134338805 a s s 134337985 134337985 a 134338417 134338417 a s 134338613 134338321 a 134338513 134338217 a s s a 134337985"
  "134337949 a 134338133 134337841 a s 134337779 134337669 s a 134338145 134338041 s 134337559 a s a"
private theorem band61HighPart90_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart90 ⟨⟨21/32,49/64⟩,⟨1/4,3/8⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart88 : Tree := .split .s band61HighPart89 band61HighPart90
private theorem band61HighPart88_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart88 ⟨⟨21/32,49/64⟩,⟨1/4,3/8⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart89_ok,band61HighPart90_ok⟩

private def band61HighPart91 : Tree := centroidTree%
  "134339271"
private theorem band61HighPart91_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart91 ⟨⟨21/32,49/64⟩,⟨3/8,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart87 : Tree := .split .r band61HighPart88 band61HighPart91
private theorem band61HighPart87_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart87 ⟨⟨21/32,49/64⟩,⟨1/4,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart88_ok,band61HighPart91_ok⟩

private def band61HighPart85 : Tree := .split .r band61HighPart86 band61HighPart87
private theorem band61HighPart85_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart85 ⟨⟨21/32,49/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart86_ok,band61HighPart87_ok⟩

private def band61HighPart92 : Tree := centroidTree%
  "114875"
private theorem band61HighPart92_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart92 ⟨⟨21/32,49/64⟩,⟨1/2,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart84 : Tree := .split .r band61HighPart85 band61HighPart92
private theorem band61HighPart84_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart84 ⟨⟨21/32,49/64⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart85_ok,band61HighPart92_ok⟩

private def band61HighPart93 : Tree := centroidTree%
  "0 134336231 134336231 a 134336673 134336673 a s 134336231 0 a 134336673 0 a s a 134337113 134337021 a 134337315 s 0 a s 134337197 0 a 0 s s 0 0"
  "a 0 s 0 s a 134338327 r r 114875 r"
private theorem band61HighPart93_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart93 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart83 : Tree := .split .a band61HighPart84 band61HighPart93
private theorem band61HighPart83_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart83 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart84_ok,band61HighPart93_ok⟩

private def band61HighPart94 : Tree := centroidTree%
  "0 134339003 134338709 a 134339023 s 134338529 a 134338931 134338333 a s 134338743 0 a 0 0 a s s 134337937 0 a 0 0 a s 0 s a 0 0"
  "a 0 s a 134340201 r r 114545 r"
private theorem band61HighPart94_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart94 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart82 : Tree := .split .s band61HighPart83 band61HighPart94
private theorem band61HighPart82_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart82 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart83_ok,band61HighPart94_ok⟩

private def band61HighPart30 : Tree := .split .a band61HighPart31 band61HighPart82
private theorem band61HighPart30_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart30 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart31_ok,band61HighPart82_ok⟩

private def band61HighPart101 : Tree := centroidTree%
  "1 0 a"
private theorem band61HighPart101_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart101 ⟨⟨7/16,35/64⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart104 : Tree := centroidTree%
  "134342795 134342795 a 134342967 134342825 a s 134342941 134342799 a 134342915 134342773 a s s 134342711 134342571 a 134342685 134342543 a s 134342657 134342515 a 134342631 134342487 a s s a 134342427"
  "134342285 a 134342399 134342255 a s 134342417 134342387 s s 134342187 134342157 s 134342127 s a a 134342931 134342905 s 134342879 s 134342647 134342619 s 134342593 s a 134342359 134342069 a 134342303"
  "134342009 a s a s 134342861 r"
private theorem band61HighPart104_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart104 ⟨⟨7/16,63/128⟩,⟨1/4,3/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart105 : Tree := centroidTree%
  "134341899 134341607 a 134341837 134341543 a s 134341313 0 a 0 0 a s a 134341775 134341479 a 134341713 0 a s 0 a s 134342169 r"
private theorem band61HighPart105_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart105 ⟨⟨63/128,35/64⟩,⟨1/4,3/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart103 : Tree := .split .a band61HighPart104 band61HighPart105
private theorem band61HighPart103_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart103 ⟨⟨7/16,35/64⟩,⟨1/4,3/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart104_ok,band61HighPart105_ok⟩

private def band61HighPart106 : Tree := centroidTree%
  "134339875"
private theorem band61HighPart106_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart106 ⟨⟨7/16,35/64⟩,⟨3/8,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart102 : Tree := .split .r band61HighPart103 band61HighPart106
private theorem band61HighPart102_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart102 ⟨⟨7/16,35/64⟩,⟨1/4,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart103_ok,band61HighPart106_ok⟩

private def band61HighPart100 : Tree := .split .r band61HighPart101 band61HighPart102
private theorem band61HighPart100_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart100 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart101_ok,band61HighPart102_ok⟩

private def band61HighPart107 : Tree := centroidTree%
  "114197"
private theorem band61HighPart107_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart107 ⟨⟨7/16,35/64⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart99 : Tree := .split .r band61HighPart100 band61HighPart107
private theorem band61HighPart99_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart99 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart100_ok,band61HighPart107_ok⟩

private def band61HighPart108 : Tree := centroidTree%
  "0 134342829 134342539 a 134342777 134342485 a s 134342725 134342431 a 134342673 134342377 a s s 134342247 134341951 a 134342189 134341891 a s 134342225 134342169 s s a 134341749 134341687 s 134341627"
  "s 134341147 a a 134339721 r r 114031 r"
private theorem band61HighPart108_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart108 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart98 : Tree := .split .s band61HighPart99 band61HighPart108
private theorem band61HighPart98_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart98 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart99_ok,band61HighPart108_ok⟩

private def band61HighPart109 : Tree := centroidTree%
  "0 134340821 134340751 s 134340221 a 134340679 134340069 a s 134340537 134339915 a 134340393 0 a s s 134339613 0 a 0 0 a s 0 s a 134339875 r r 114197"
  "r"
private theorem band61HighPart109_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart109 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart97 : Tree := .split .a band61HighPart98 band61HighPart109
private theorem band61HighPart97_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart97 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart98_ok,band61HighPart109_ok⟩

private def band61HighPart110 : Tree := centroidTree%
  "0 0 0 a 0 s 0 a 134339823 r r 114197 r"
private theorem band61HighPart110_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart110 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart96 : Tree := .split .a band61HighPart97 band61HighPart110
private theorem band61HighPart96_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart96 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart97_ok,band61HighPart110_ok⟩

private def band61HighPart112 : Tree := centroidTree%
  "0 134342709 121839 r 134342659 s 134342609 s 134342113 134342003 s a 134341505 134340883 a 134341383 134340751 a s a 134340251 134339609 a 134340325 s 134339189 a a r 113867 r 134337879"
  "0 a 113867 r 0 134331595 r a a"
private theorem band61HighPart112_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart112 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart114 : Tree := centroidTree%
  "0 134342507 134341891 a 134342405 0 a s 134339411 r 134341261 134340619 a 134341139 134340487 a s a r 134340185 0 134339823 134339149 a r s 134338869 a a 0 0 a"
  "a"
private theorem band61HighPart114_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart114 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart115 : Tree := centroidTree%
  "134331429 134331429 a 86941 0 0 63789 0 s a 63789 63623 0 s 63623 63559 0 s 63559 0 s a s a s 63789 63623 63559 63525 0 r s"
  "63559 63525 0 r s a s 63623 63559 63525 0 r s 63559 63525 0 r s a s a s a a a r r"
private theorem band61HighPart115_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart115 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart113 : Tree := .split .r band61HighPart114 band61HighPart115
private theorem band61HighPart113_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart113 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart114_ok,band61HighPart115_ok⟩

private def band61HighPart111 : Tree := .split .s band61HighPart112 band61HighPart113
private theorem band61HighPart111_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart111 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart112_ok,band61HighPart113_ok⟩

private def band61HighPart95 : Tree := .split .s band61HighPart96 band61HighPart111
private theorem band61HighPart95_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart95 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart96_ok,band61HighPart111_ok⟩

private def band61HighPart29 : Tree := .split .s band61HighPart30 band61HighPart95
private theorem band61HighPart29_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart29 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart30_ok,band61HighPart95_ok⟩

private def band61HighPart5 : Tree := .split .a band61HighPart6 band61HighPart29
private theorem band61HighPart5_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart6_ok,band61HighPart29_ok⟩

private def band61HighPart3 : Tree := .split .s band61HighPart4 band61HighPart5
private theorem band61HighPart3_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart4_ok,band61HighPart5_ok⟩

private def band61HighPart119 : Tree := centroidTree%
  "67219349"
private theorem band61HighPart119_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart119 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart122 : Tree := centroidTree%
  "114381 112461 67223245 0 67222293 67222771 134332109 s 67222771 134332109 s a s r a 134332109 r s a"
private theorem band61HighPart122_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart122 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart123 : Tree := centroidTree%
  "0 115319 67225109 0 a s 0 0 a 0 s s 67224183 0 a 0 0 a s 0 s a 134335785 r r 134332949 r 0 67223715 134333047 s 134332579"
  "134333047 s a 134333973 134333481 a s 134333707 134333141 a 134333379 134332799 a s s 134333047 134332729 a 134332923 134332363 a s 134332571 134331999 a 134332217 134331633 a s s a r"
  "134332949 r a"
private theorem band61HighPart123_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart123 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart121 : Tree := .split .s band61HighPart122 band61HighPart123
private theorem band61HighPart121_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart121 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart122_ok,band61HighPart123_ok⟩

private def band61HighPart124 : Tree := centroidTree%
  "0 67221325 0 0 a s 0 s 134334419 r 67220345 134330189 134330189 a s 67220345 134330189 134329675 a s a 134330817 134330283 a 134330387 134329841 a s 134329747 134329209 a 0"
  "0 a s a s 134329959 0 a 0 s 0 a 0 0 a s s a r 134333277 r"
private theorem band61HighPart124_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart124 ⟨⟨35/32,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart120 : Tree := .split .a band61HighPart121 band61HighPart124
private theorem band61HighPart120_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart120 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart121_ok,band61HighPart124_ok⟩

private def band61HighPart118 : Tree := .split .s band61HighPart119 band61HighPart120
private theorem band61HighPart118_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart118 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart119_ok,band61HighPart120_ok⟩

private def band61HighPart126 : Tree := centroidTree%
  "67215195 67217307 0 67219349 67218335 67219349 67218845 0 134328213 r s a s a 67218335 0 0 a s 0 0 a 0 s a a r 134328213 r s 67217307 0"
  "s 67216261 0 s 0 s a 0 0 a 0 s a 134328213 r a s"
private theorem band61HighPart126_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart126 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart127 : Tree := centroidTree%
  "0 134329209 0 134328713 r 0 134328867 r s a 134329149 0 a s 0 134328597 r 0 s 0 a 0 0 a s a 0 0 a 0 s 0"
  "a s r 0 0 a 0 s a 0 0 a s 134331435 r 0 134326371 r 0 134325249 r s 0 134324129 r 67214143 s s 0 134324305 r 0"
  "134323079 r s 67212991 67211765 s s a a"
private theorem band61HighPart127_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart127 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart125 : Tree := .split .s band61HighPart126 band61HighPart127
private theorem band61HighPart125_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart125 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart126_ok,band61HighPart127_ok⟩

private def band61HighPart117 : Tree := .split .a band61HighPart118 band61HighPart125
private theorem band61HighPart117_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart117 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart118_ok,band61HighPart125_ok⟩

private def band61HighPart130 : Tree := centroidTree%
  "0 134335387 134334807 a 134335107 134334517 a s 134335095 134334821 s s 134334225 134333639 a 134334195 s 134333897 s a 134333331 134333009 s 134332155 a 134332687 0 a s a 134334547 134333301"
  "a 134334543 s 134332617 a s r 134332603 r 0 0 a 0 s 134331541 r 0 134329177 r 0 134328359 r s a 0 134330103 r 0 134329383 r s 0"
  "134327541 r 0 134326723 r s a s a"
private theorem band61HighPart130_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart130 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart131 : Tree := centroidTree%
  "0 134326775 r 0 134325857 r s 0 134324343 r 67214461 s a 67216075 106293 s 104577 a s 67213021 101677 a 101913 99227 a s a"
private theorem band61HighPart131_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart131 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart129 : Tree := .split .a band61HighPart130 band61HighPart131
private theorem band61HighPart129_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart129 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart130_ok,band61HighPart131_ok⟩

private def band61HighPart132 : Tree := centroidTree%
  "0 0 a 0 s 0 a 0 a 134331925 134331595 134331429 134331337 134304549 134304501 63559 4 4 4 4 45753 0 s a a a a r r 0 63559 0"
  "s 0 a r 0 a 0 a 0 a a s r s 0 0 a a s s r"
private theorem band61HighPart132_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart132 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart128 : Tree := .split .s band61HighPart129 band61HighPart132
private theorem band61HighPart128_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart128 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart129_ok,band61HighPart132_ok⟩

private def band61HighPart116 : Tree := .split .s band61HighPart117 band61HighPart128
private theorem band61HighPart116_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart116 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart117_ok,band61HighPart128_ok⟩

private def band61HighPart2 : Tree := .split .a band61HighPart3 band61HighPart116
private theorem band61HighPart2_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart3_ok,band61HighPart116_ok⟩

private def band61HighPart0 : Tree := .split .s band61HighPart1 band61HighPart2
private theorem band61HighPart0_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart1_ok,band61HighPart2_ok⟩

private def band61HighPart135 : Tree := centroidTree%
  "67188041"
private theorem band61HighPart135_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart135 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart137 : Tree := centroidTree%
  "67200619"
private theorem band61HighPart137_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart137 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart139 : Tree := centroidTree%
  "67210737 67205909 67210737 67208375 0 134319601 r s a 67208375 0 134319313 r s 0 134317239 r 0 134317699 r s a a s a"
private theorem band61HighPart139_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart139 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart141 : Tree := centroidTree%
  "67205909 0 134317239 r 0 134316081 r s 0 134316747 r 0 134314459 r s a s 67203329 0 134314773 r s 67203329 0 0 r s a 0 134315231 r 0"
  "134312833 r s 0 134313709 r 0 134311203 r s a s a"
private theorem band61HighPart141_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart141 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart142 : Tree := centroidTree%
  "67203329 0 0 r s 0 0 r 67200707 s s 0 0 r 0 0 r s 0 0 r 67199071 s s a 0 0 r 0 0 r s"
  "0 0 r 0 0 r s a 0 0 r 67197433 s 0 0 r 67195795 s a s a"
private theorem band61HighPart142_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart142 ⟨⟨49/16,7/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart140 : Tree := .split .a band61HighPart141 band61HighPart142
private theorem band61HighPart140_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart140 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart141_ok,band61HighPart142_ok⟩

private def band61HighPart138 : Tree := .split .a band61HighPart139 band61HighPart140
private theorem band61HighPart138_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart138 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart139_ok,band61HighPart140_ok⟩

private def band61HighPart136 : Tree := .split .s band61HighPart137 band61HighPart138
private theorem band61HighPart136_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart136 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart137_ok,band61HighPart138_ok⟩

private def band61HighPart134 : Tree := .split .s band61HighPart135 band61HighPart136
private theorem band61HighPart134_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart134 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart135_ok,band61HighPart136_ok⟩

private def band61HighPart146 : Tree := centroidTree%
  "67213009 0 0 a 0 0 a a s 0 0 a s 134328213 r 0 0 a 0 s 134324059 r 0 134321873 r 0 134320831 r s a 0 134321093"
  "r 0 134319553 r s 0 134319185 r 67208675 s a s a 0 134322221 r 67212027 s 67211259 67209825 s a 67210699 67208391 a s 67209151 67207031 a 67206071 67203739 a"
  "s a s"
private theorem band61HighPart146_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart146 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart147 : Tree := centroidTree%
  "0 134320773 r 0 134319021 r s 67208405 67206653 s s 0 134319063 r 0 134317203 r s 67206481 67204623 s s a 0 134317347 r 67206517 s 0 134315625 r 67204687"
  "s a 67204551 67202613 a s a 67204901 67202763 a 67202847 s 67200619 67198467 a 67198199 s a s"
private theorem band61HighPart147_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart147 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart145 : Tree := .split .a band61HighPart146 band61HighPart147
private theorem band61HighPart145_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart145 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart146_ok,band61HighPart147_ok⟩

private def band61HighPart148 : Tree := centroidTree%
  "0 134313899 r 67202853 s 67203305 67201015 s a 67200671 67198725 a s 67197735 0 s s 67201571 67199173 s 67199833 a 67196773 67194819 a s 67193451 s a 67198091 67196347 a"
  "67194221 s 67194601 67192851 a 67190327 s a 0 0 a s a"
private theorem band61HighPart148_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart148 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart144 : Tree := .split .a band61HighPart145 band61HighPart148
private theorem band61HighPart144_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart144 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart145_ok,band61HighPart148_ok⟩

private def band61HighPart149 : Tree := centroidTree%
  "0 0 a 134324719 0 0 a 0 a s r 0 0 a a"
private theorem band61HighPart149_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart149 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61HighPart143 : Tree := .split .s band61HighPart144 band61HighPart149
private theorem band61HighPart143_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart143 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart144_ok,band61HighPart149_ok⟩

private def band61HighPart133 : Tree := .split .s band61HighPart134 band61HighPart143
private theorem band61HighPart133_ok : accepts sharedFloor WideLog.register (1) band61High band61HighPart133 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart134_ok,band61HighPart143_ok⟩

def band61HighTree : Tree := .split .a band61HighPart0 band61HighPart133
private theorem band61HighTree_ok : accepts sharedFloor WideLog.register (1) band61High band61HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61HighPart0_ok,band61HighPart133_ok⟩

theorem band61High_checked : check sharedFloor WideLog.register (1) band61High band61HighTree band61Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band61HighTree_ok⟩

def band61Low : Band := ⟨60,62,20441/10000,41054/10000⟩

private def band61LowPart1 : Tree := centroidTree%
  "67210737"
private theorem band61LowPart1_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart5 : Tree := centroidTree%
  "2"
private theorem band61LowPart5_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart5 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart7 : Tree := centroidTree%
  "110485"
private theorem band61LowPart7_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart7 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart9 : Tree := centroidTree%
  "118057"
private theorem band61LowPart9_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart9 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart11 : Tree := centroidTree%
  "114381"
private theorem band61LowPart11_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart11 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart13 : Tree := centroidTree%
  "118057"
private theorem band61LowPart13_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart13 ⟨⟨21/32,49/64⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart15 : Tree := centroidTree%
  "116245"
private theorem band61LowPart15_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart15 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨11/16,23/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart18 : Tree := centroidTree%
  "117157 1 117609 118057 134335785 a 118057 134335785 a r s 134335337 134335337 a 134335337 134335337 a r 134335785 134335785 a 134335785 134335785 a r s a r s"
private theorem band61LowPart18_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart18 ⟨⟨49/64,105/128⟩,⟨0,1/2⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart19 : Tree := centroidTree%
  "116703 1 134334885 134334885 a 134334885 134334885 a r r s 1 67225567 134334431 a 67225567 134334431 a r 134334885 134334885 a 134334885 134334885 a r s r a 1 134335337 134335337"
  "a 134335337 134335337 a r 134335785 134335785 a 134335785 134335785 a r s r 1 134335337 134335337 a 134335337 134335337 a r 134335785 s r a s"
private theorem band61LowPart19_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart19 ⟨⟨105/128,7/8⟩,⟨0,1/2⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart17 : Tree := .split .a band61LowPart18 band61LowPart19
private theorem band61LowPart17_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart17 ⟨⟨49/64,7/8⟩,⟨0,1/2⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart18_ok,band61LowPart19_ok⟩

private def band61LowPart20 : Tree := centroidTree%
  "117157 117609 118057 134335785 a 134335785 r s 134335337 134335337 a 134335337 r 134335785 134335785 a 134335785 r s a s 116703 134334885 134334885 a 134334885 r s 67225567 134334431 a 134334431"
  "r 134334885 134334885 a 134334885 r s a 134335337 134335337 a 134335337 r 134335785 134335785 a 134335785 r s 134335337 134335337 a 134335337 r 134335785 s a s a 95143 r"
private theorem band61LowPart20_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart20 ⟨⟨49/64,7/8⟩,⟨1/2,1⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart16 : Tree := .split .r band61LowPart17 band61LowPart20
private theorem band61LowPart16_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart16 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart17_ok,band61LowPart20_ok⟩

private def band61LowPart14 : Tree := .split .s band61LowPart15 band61LowPart16
private theorem band61LowPart14_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart14 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart15_ok,band61LowPart16_ok⟩

private def band61LowPart12 : Tree := .split .a band61LowPart13 band61LowPart14
private theorem band61LowPart12_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart12 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart13_ok,band61LowPart14_ok⟩

private def band61LowPart10 : Tree := .split .s band61LowPart11 band61LowPart12
private theorem band61LowPart10_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart10 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart11_ok,band61LowPart12_ok⟩

private def band61LowPart8 : Tree := .split .a band61LowPart9 band61LowPart10
private theorem band61LowPart8_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart8 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart9_ok,band61LowPart10_ok⟩

private def band61LowPart6 : Tree := .split .s band61LowPart7 band61LowPart8
private theorem band61LowPart6_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart6 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart7_ok,band61LowPart8_ok⟩

private def band61LowPart4 : Tree := .split .a band61LowPart5 band61LowPart6
private theorem band61LowPart4_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart5_ok,band61LowPart6_ok⟩

private def band61LowPart24 : Tree := centroidTree%
  "2"
private theorem band61LowPart24_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart24 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart26 : Tree := centroidTree%
  "2"
private theorem band61LowPart26_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart26 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart28 : Tree := centroidTree%
  "2"
private theorem band61LowPart28_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart28 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart30 : Tree := centroidTree%
  "2"
private theorem band61LowPart30_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart30 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart33 : Tree := centroidTree%
  "2"
private theorem band61LowPart33_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart33 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart35 : Tree := centroidTree%
  "6"
private theorem band61LowPart35_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart35 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart37 : Tree := centroidTree%
  "2"
private theorem band61LowPart37_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart37 ⟨⟨49/128,105/256⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart39 : Tree := centroidTree%
  "6"
private theorem band61LowPart39_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart39 ⟨⟨105/256,7/16⟩,⟨0,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart41 : Tree := centroidTree%
  "6 6 6 1 6 1 6 6 134342287 134342287 a s a 6 6 134342389 a s 134342337 1 a 1 1 a s a s r a 1 6 6"
  "6 134342591 134342591 a s a s 6 134342439 a 134342491 1 a s 1 s 1 a a r s r r a r"
private theorem band61LowPart41_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart41 ⟨⟨105/256,7/16⟩,⟨0,1/4⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart44 : Tree := centroidTree%
  "6"
private theorem band61LowPart44_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart44 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart47 : Tree := centroidTree%
  "6 6 6 134342287 134342287 a 134342287 134342287 a r s 6 134342287 134342287 a 134342287 134342287 a r s r a 6 6 134342389 a 6 134342389 a r s 6"
  "6 134342389 a 6 134342389 a r s r 134342337 134342337 a 134342337 134342337 a r 134342389 134342389 a 134342389 134342389 a r s 134342337 134342337 a 134342337 134342337 a r 134342389"
  "134342389 a 134342389 134342389 a r s r a s a"
private theorem band61LowPart47_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart47 ⟨⟨217/512,7/16⟩,⟨1/4,5/16⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart48 : Tree := centroidTree%
  "6 6 6 134342287 134342287 a 134342287 134342287 a r s 6 134342287 134342287 a 134342287 134342287 a r s r a 6 6 134342389 a 6 134342389 a r s 6"
  "6 134342389 a 6 134342389 a r s r 134342337 134342337 a 134342337 134342337 a r 134342389 134342389 a 134342389 134342389 a r s 134342337 134342337 a 134342337 134342337 a r 134342389"
  "134342389 a 134342389 134342389 a r s r a s a"
private theorem band61LowPart48_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart48 ⟨⟨217/512,7/16⟩,⟨5/16,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart46 : Tree := .split .r band61LowPart47 band61LowPart48
private theorem band61LowPart46_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart46 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart47_ok,band61LowPart48_ok⟩

private def band61LowPart50 : Tree := centroidTree%
  "6 6 6 134342591 134342591 a 134342591 134342591 a r s 6 134342591 134342591 a 134342591 134342591 a r s r 6 134342591 134342591 a 134342591 134342591 a r s 6 134342591"
  "134342591 a 134342591 134342591 a r s r r a s"
private theorem band61LowPart50_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart50 ⟨⟨217/512,441/1024⟩,⟨1/4,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart53 : Tree := centroidTree%
  "6 134342439 a 6 134342439 a r 134342491 134342491 a 134342491 134342491 a r s 6 134342439 a 6 134342439 a r 134342491 134342491 a 134342491 134342491 a r s r 134342541"
  "134342541 a 134342541 134342541 a r 134342591 s 134342541 134342541 a 134342541 134342541 a r 134342591 s r s"
private theorem band61LowPart53_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart53 ⟨⟨441/1024,889/2048⟩,⟨1/4,5/16⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart54 : Tree := centroidTree%
  "6 134342439 a 6 134342439 a r 134342491 134342491 a 134342491 134342491 a r s 6 134342439 a 6 134342439 a r 134342491 134342491 a 134342491 134342491 a r s r 134342541"
  "134342541 a 134342541 134342541 a r 134342591 s 134342541 134342541 a 134342541 134342541 a r 134342591 s r s"
private theorem band61LowPart54_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart54 ⟨⟨441/1024,889/2048⟩,⟨5/16,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart52 : Tree := .split .r band61LowPart53 band61LowPart54
private theorem band61LowPart52_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart52 ⟨⟨441/1024,889/2048⟩,⟨1/4,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart53_ok,band61LowPart54_ok⟩

private def band61LowPart55 : Tree := centroidTree%
  "134342439 134342439 a 134342439 134342439 a r 134342491 s 134342439 134342439 a 134342439 134342439 a r 134342491 s r 134342591 s 134342439 134342439 a 134342439 134342439 a r 134342491 s 134342439 134342439"
  "a 134342439 134342439 a r 134342491 s r 134342591 s r"
private theorem band61LowPart55_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart55 ⟨⟨889/2048,7/16⟩,⟨1/4,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart51 : Tree := .split .a band61LowPart52 band61LowPart55
private theorem band61LowPart51_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart51 ⟨⟨441/1024,7/16⟩,⟨1/4,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart52_ok,band61LowPart55_ok⟩

private def band61LowPart49 : Tree := .split .a band61LowPart50 band61LowPart51
private theorem band61LowPart49_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart49 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart50_ok,band61LowPart51_ok⟩

private def band61LowPart45 : Tree := .split .s band61LowPart46 band61LowPart49
private theorem band61LowPart45_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart45 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart46_ok,band61LowPart49_ok⟩

private def band61LowPart43 : Tree := .split .a band61LowPart44 band61LowPart45
private theorem band61LowPart43_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart43 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart44_ok,band61LowPart45_ok⟩

private def band61LowPart57 : Tree := centroidTree%
  "6"
private theorem band61LowPart57_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart57 ⟨⟨105/256,217/512⟩,⟨3/8,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart59 : Tree := centroidTree%
  "6 6 6 134342287 134342287 a 134342287 134342287 a r s 6 134342287 134342287 a 134342287 134342287 a r s r a 6 6 134342389 a 6 134342389 a r s 6"
  "6 134342389 a 6 134342389 a r s r 134342337 134342337 a 134342337 134342337 a r 134342389 134342389 a 134342389 134342389 a r s 134342337 134342337 a 134342337 134342337 a r 134342389"
  "134342389 a 134342389 134342389 a r s r a s a 134342389 r"
private theorem band61LowPart59_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart59 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart62 : Tree := centroidTree%
  "6 6 6 134342591 134342591 a 134342591 134342591 a r s 6 134342591 134342591 a 134342591 134342591 a r s r a s"
private theorem band61LowPart62_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart62 ⟨⟨217/512,441/1024⟩,⟨3/8,7/16⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart63 : Tree := centroidTree%
  "6 134342439 a 6 134342439 a r 134342491 134342491 a 134342491 134342491 a r s 6 134342439 a 6 134342439 a r 134342491 134342491 a 134342491 134342491 a r s r 134342541"
  "134342541 a 134342541 134342541 a r 134342591 s 134342541 134342541 a 134342541 134342541 a r 134342591 s r s 134342439 134342439 a 134342439 134342439 a r 134342491 s 134342439 134342439 a 134342439"
  "134342439 a r 134342491 s r 134342591 s a"
private theorem band61LowPart63_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart63 ⟨⟨441/1024,7/16⟩,⟨3/8,7/16⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart61 : Tree := .split .a band61LowPart62 band61LowPart63
private theorem band61LowPart61_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart61 ⟨⟨217/512,7/16⟩,⟨3/8,7/16⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart62_ok,band61LowPart63_ok⟩

private def band61LowPart64 : Tree := centroidTree%
  "134342591"
private theorem band61LowPart64_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart64 ⟨⟨217/512,7/16⟩,⟨7/16,1/2⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart60 : Tree := .split .r band61LowPart61 band61LowPart64
private theorem band61LowPart60_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart60 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart61_ok,band61LowPart64_ok⟩

private def band61LowPart58 : Tree := .split .s band61LowPart59 band61LowPart60
private theorem band61LowPart58_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart58 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart59_ok,band61LowPart60_ok⟩

private def band61LowPart56 : Tree := .split .a band61LowPart57 band61LowPart58
private theorem band61LowPart56_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart56 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart57_ok,band61LowPart58_ok⟩

private def band61LowPart42 : Tree := .split .r band61LowPart43 band61LowPart56
private theorem band61LowPart42_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart42 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart43_ok,band61LowPart56_ok⟩

private def band61LowPart40 : Tree := .split .r band61LowPart41 band61LowPart42
private theorem band61LowPart40_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart40 ⟨⟨105/256,7/16⟩,⟨0,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart41_ok,band61LowPart42_ok⟩

private def band61LowPart38 : Tree := .split .s band61LowPart39 band61LowPart40
private theorem band61LowPart38_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart38 ⟨⟨105/256,7/16⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart39_ok,band61LowPart40_ok⟩

private def band61LowPart36 : Tree := .split .a band61LowPart37 band61LowPart38
private theorem band61LowPart36_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart36 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart37_ok,band61LowPart38_ok⟩

private def band61LowPart34 : Tree := .split .s band61LowPart35 band61LowPart36
private theorem band61LowPart34_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart34 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart35_ok,band61LowPart36_ok⟩

private def band61LowPart32 : Tree := .split .a band61LowPart33 band61LowPart34
private theorem band61LowPart32_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart32 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart33_ok,band61LowPart34_ok⟩

private def band61LowPart65 : Tree := centroidTree%
  "134342591"
private theorem band61LowPart65_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart65 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart31 : Tree := .split .r band61LowPart32 band61LowPart65
private theorem band61LowPart31_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart31 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart32_ok,band61LowPart65_ok⟩

private def band61LowPart29 : Tree := .split .s band61LowPart30 band61LowPart31
private theorem band61LowPart29_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart29 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart30_ok,band61LowPart31_ok⟩

private def band61LowPart27 : Tree := .split .a band61LowPart28 band61LowPart29
private theorem band61LowPart27_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart27 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart28_ok,band61LowPart29_ok⟩

private def band61LowPart25 : Tree := .split .s band61LowPart26 band61LowPart27
private theorem band61LowPart25_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart25 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart26_ok,band61LowPart27_ok⟩

private def band61LowPart23 : Tree := .split .a band61LowPart24 band61LowPart25
private theorem band61LowPart23_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart23 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart24_ok,band61LowPart25_ok⟩

private def band61LowPart67 : Tree := centroidTree%
  "2"
private theorem band61LowPart67_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart67 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart70 : Tree := centroidTree%
  "2"
private theorem band61LowPart70_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart70 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart74 : Tree := centroidTree%
  "2"
private theorem band61LowPart74_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart74 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart78 : Tree := centroidTree%
  "6"
private theorem band61LowPart78_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart78 ⟨⟨49/128,105/256⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart80 : Tree := centroidTree%
  "6"
private theorem band61LowPart80_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart80 ⟨⟨105/256,7/16⟩,⟨0,1/8⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart82 : Tree := centroidTree%
  "1"
private theorem band61LowPart82_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart82 ⟨⟨105/256,7/16⟩,⟨1/8,3/16⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart84 : Tree := centroidTree%
  "1"
private theorem band61LowPart84_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart84 ⟨⟨105/256,7/16⟩,⟨3/16,7/32⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart86 : Tree := centroidTree%
  "6 6 6 6 1 6 134342995 a r s s 6 1 6 134342895 a r s 134342945 134342995 s s a a s 1 1 6 6 134342693 a s"
  "6 134342743 a 134342795 s s 134342643 1 a 1 1 a s 1 s a 134342895 1 a 1 s s r r 1 a a"
private theorem band61LowPart86_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart86 ⟨⟨105/256,7/16⟩,⟨7/32,1/4⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart87 : Tree := centroidTree%
  "1 6 6 6 134343197 s s a 134343047 134343097 s 134343197 s 1 a a 6 134343297 s 134343397 s 134343297 134343373 s a 1 a s r 1 a"
private theorem band61LowPart87_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart87 ⟨⟨105/256,7/16⟩,⟨7/32,1/4⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart85 : Tree := .split .s band61LowPart86 band61LowPart87
private theorem band61LowPart85_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart85 ⟨⟨105/256,7/16⟩,⟨7/32,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart86_ok,band61LowPart87_ok⟩

private def band61LowPart83 : Tree := .split .r band61LowPart84 band61LowPart85
private theorem band61LowPart83_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart83 ⟨⟨105/256,7/16⟩,⟨3/16,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart84_ok,band61LowPart85_ok⟩

private def band61LowPart81 : Tree := .split .r band61LowPart82 band61LowPart83
private theorem band61LowPart81_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart81 ⟨⟨105/256,7/16⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart82_ok,band61LowPart83_ok⟩

private def band61LowPart79 : Tree := .split .r band61LowPart80 band61LowPart81
private theorem band61LowPart79_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart79 ⟨⟨105/256,7/16⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart80_ok,band61LowPart81_ok⟩

private def band61LowPart77 : Tree := .split .a band61LowPart78 band61LowPart79
private theorem band61LowPart77_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart77 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart78_ok,band61LowPart79_ok⟩

private def band61LowPart89 : Tree := centroidTree%
  "6"
private theorem band61LowPart89_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart89 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart94 : Tree := centroidTree%
  "6"
private theorem band61LowPart94_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart94 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart96 : Tree := centroidTree%
  "6 6 6 6 134342995 a 6 134342995 a r s 6 6 134342995 a 6 134342995 a r s r s 6 6 134342895 a 6 134342895 a r s 6"
  "6 134342895 a 6 134342895 a r s r 134342945 134342995 s 134342945 134342995 s r s a a"
private theorem band61LowPart96_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart96 ⟨⟨105/256,217/512⟩,⟨1/4,5/16⟩,⟨225/256,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart97 : Tree := centroidTree%
  "6 6 6 6 134342995 a 6 134342995 a r s 6 6 134342995 a 6 134342995 a r s r s 6 6 134342895 a 6 134342895 a r s 6"
  "6 134342895 a 6 134342895 a r s r 134342945 134342995 s 134342945 134342995 s r s a a"
private theorem band61LowPart97_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart97 ⟨⟨105/256,217/512⟩,⟨5/16,3/8⟩,⟨225/256,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart95 : Tree := .split .r band61LowPart96 band61LowPart97
private theorem band61LowPart95_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart95 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨225/256,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart96_ok,band61LowPart97_ok⟩

private def band61LowPart93 : Tree := .split .s band61LowPart94 band61LowPart95
private theorem band61LowPart93_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart93 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart94_ok,band61LowPart95_ok⟩

private def band61LowPart101 : Tree := centroidTree%
  "6 6 134342693 a 6 134342693 a r s 6 6 134342693 a 6 134342693 a r s r 6 134342743 a 6 134342743 a r 134342795 s 6 134342743 a 6"
  "134342743 a r 134342795 s r s 6 6 134342693 a 6 134342693 a r s 6 6 134342693 a 6 134342693 a r s r 6 134342743 a 6 134342743 a"
  "r 134342795 s 6 134342743 a 6 134342743 a r 134342795 s r s r"
private theorem band61LowPart101_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart101 ⟨⟨217/512,875/2048⟩,⟨1/4,3/8⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart102 : Tree := centroidTree%
  "134342643 134342643 a 134342643 134342643 a r 134342693 134342693 a 134342693 134342693 a r s 134342643 134342643 a 134342643 134342643 a r 134342693 134342693 a 134342693 134342693 a r s r 134342795"
  "s 134342643 134342643 a 134342643 134342643 a r 134342693 134342693 a 134342693 134342693 a r s 134342643 134342643 a 134342643 134342643 a r 134342693 134342693 a 134342693 134342693 a r s r"
  "134342795 s r"
private theorem band61LowPart102_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart102 ⟨⟨875/2048,441/1024⟩,⟨1/4,3/8⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart100 : Tree := .split .a band61LowPart101 band61LowPart102
private theorem band61LowPart100_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart100 ⟨⟨217/512,441/1024⟩,⟨1/4,3/8⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart101_ok,band61LowPart102_ok⟩

private def band61LowPart103 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342693 134342693 a 134342693 134342693 a r r 134342795 134342795 a 134342795 134342795 a r 134342795 134342795 a 134342795 134342795 a r r s"
private theorem band61LowPart103_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart103 ⟨⟨441/1024,7/16⟩,⟨1/4,3/8⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart99 : Tree := .split .a band61LowPart100 band61LowPart103
private theorem band61LowPart99_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart99 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart100_ok,band61LowPart103_ok⟩

private def band61LowPart104 : Tree := centroidTree%
  "134342895 134342895 a 134342895 134342895 a r 134342895 134342895 a 134342895 134342895 a r r 134342995 134342995 a 134342995 134342995 a r 134342995 134342995 a 134342995 134342995 a r r s 134342895"
  "134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s r a"
private theorem band61LowPart104_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart104 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨225/256,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart98 : Tree := .split .s band61LowPart99 band61LowPart104
private theorem band61LowPart98_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart98 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart99_ok,band61LowPart104_ok⟩

private def band61LowPart92 : Tree := .split .a band61LowPart93 band61LowPart98
private theorem band61LowPart92_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart92 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart93_ok,band61LowPart98_ok⟩

private def band61LowPart107 : Tree := centroidTree%
  "6 6 6 134343197 s 6 134343197 s r s 6 6 134343197 s 6 134343197 s r s r a 134343047 134343097 s 134343047 134343097 s r 134343197 s 134343047 134343097"
  "s 134343047 134343097 s r 134343197 s r 134343197 a a"
private theorem band61LowPart107_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart107 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart108 : Tree := centroidTree%
  "6 134343297 s 6 134343297 s r 134343397 s 6 134343297 s 6 134343297 s r 134343397 s r 134343297 134343373 s 134343297 134343373 s r a 134343297 134343245 a 134343297 134343245"
  "a r 134343303 134343233 a 134343303 134343233 a r s 134343297 134343245 a 134343297 134343245 a r 134343303 134343233 a 134343303 134343233 a r s r a"
private theorem band61LowPart108_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart108 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart106 : Tree := .split .s band61LowPart107 band61LowPart108
private theorem band61LowPart106_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart106 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart107_ok,band61LowPart108_ok⟩

private def band61LowPart110 : Tree := centroidTree%
  "134343097 134343097 a 134343097 134343097 a r 134343187 134343117 a 134343187 134343117 a r s 134343097 134343097 a 134343097 134343097 a r 134343187 134343117 a 134343187 134343117 a r s r 134343175"
  "134343105 a 134343175 134343105 a r 134343163 134343093 a 134343163 134343093 a r s 134343175 134343105 a 134343175 134343105 a r 134343163 134343093 a 134343163 134343093 a r s r s"
private theorem band61LowPart110_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart110 ⟨⟨217/512,441/1024⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart111 : Tree := centroidTree%
  "134343061 134342989 a 134343061 134342989 a r 134343047 134342977 a 134343047 134342977 a r s 134343061 134342989 a 134343061 134342989 a r 134343047 134342977 a 134343047 134342977 a r s r 134343055"
  "s"
private theorem band61LowPart111_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart111 ⟨⟨441/1024,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart109 : Tree := .split .a band61LowPart110 band61LowPart111
private theorem band61LowPart109_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart109 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart110_ok,band61LowPart111_ok⟩

private def band61LowPart105 : Tree := .split .a band61LowPart106 band61LowPart109
private theorem band61LowPart105_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart105 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart106_ok,band61LowPart109_ok⟩

private def band61LowPart91 : Tree := .split .s band61LowPart92 band61LowPart105
private theorem band61LowPart91_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart91 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart92_ok,band61LowPart105_ok⟩

private def band61LowPart114 : Tree := centroidTree%
  "6 6 6 6 6 134342995 a 6 134342995 a r s 6 6 134342995 a 134342995 r s r s 6 6 134342895 a 6 134342895 a r s 6 6"
  "134342895 a 134342895 r s r 134342945 134342995 s 134342945 134342995 s r s a a 134342995 r s"
private theorem band61LowPart114_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart114 ⟨⟨105/256,217/512⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart118 : Tree := centroidTree%
  "6 6 134342693 a 6 134342693 a r s 6 6 134342693 a 6 134342693 a r s r 6 134342743 a 6 134342743 a r 134342795 s 6 134342743 a 6"
  "134342743 a r 134342795 s r s 134342643 134342643 a 134342643 134342643 a r 134342693 134342693 a 134342693 134342693 a r s 134342643 134342643 a 134342643 134342643 a r 134342693 134342693 a"
  "134342693 134342693 a r s r 134342795 s a"
private theorem band61LowPart118_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart118 ⟨⟨217/512,441/1024⟩,⟨3/8,7/16⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart119 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s"
private theorem band61LowPart119_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart119 ⟨⟨441/1024,7/16⟩,⟨3/8,7/16⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart117 : Tree := .split .a band61LowPart118 band61LowPart119
private theorem band61LowPart117_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart117 ⟨⟨217/512,7/16⟩,⟨3/8,7/16⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart118_ok,band61LowPart119_ok⟩

private def band61LowPart120 : Tree := centroidTree%
  "134342795"
private theorem band61LowPart120_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart120 ⟨⟨217/512,7/16⟩,⟨7/16,1/2⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart116 : Tree := .split .r band61LowPart117 band61LowPart120
private theorem band61LowPart116_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart116 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart117_ok,band61LowPart120_ok⟩

private def band61LowPart121 : Tree := centroidTree%
  "134342895 134342895 a 134342895 134342895 a r 134342895 r 134342995 134342995 a 134342995 134342995 a r 134342995 r s 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a"
  "r s 134342995 r a"
private theorem band61LowPart121_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart121 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨225/256,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart115 : Tree := .split .s band61LowPart116 band61LowPart121
private theorem band61LowPart115_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart115 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart116_ok,band61LowPart121_ok⟩

private def band61LowPart113 : Tree := .split .a band61LowPart114 band61LowPart115
private theorem band61LowPart113_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart113 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart114_ok,band61LowPart115_ok⟩

private def band61LowPart123 : Tree := centroidTree%
  "6 6 6 134343197 s 6 134343197 s r s a 134343047 134343097 s 134343047 134343097 s r 134343197 s 134343197 a a 134343197 r 6 134343297 s 6 134343297 s r"
  "134343397 s 134343397 r 134343297 134343373 s 134343385 r a 134343297 134343245 a 134343297 134343245 a r 134343303 134343233 a 134343303 134343233 a r s 134343335 r a s"
private theorem band61LowPart123_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart123 ⟨⟨105/256,217/512⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart124 : Tree := centroidTree%
  "134343097 134343097 a 134343097 134343097 a r 134343187 134343117 a 134343187 134343117 a r s 134343197 r 134343175 134343105 a 134343175 134343105 a r 134343163 134343093 a 134343163 134343093 a r s"
  "134343195 r s 134343061 134342989 a 134343061 134342989 a r 134343047 134342977 a 134343047 134342977 a r s 134343081 r 134343055 s a"
private theorem band61LowPart124_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart124 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart122 : Tree := .split .a band61LowPart123 band61LowPart124
private theorem band61LowPart122_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart122 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart123_ok,band61LowPart124_ok⟩

private def band61LowPart112 : Tree := .split .s band61LowPart113 band61LowPart122
private theorem band61LowPart112_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart112 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart113_ok,band61LowPart122_ok⟩

private def band61LowPart90 : Tree := .split .r band61LowPart91 band61LowPart112
private theorem band61LowPart90_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart90 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart91_ok,band61LowPart112_ok⟩

private def band61LowPart88 : Tree := .split .a band61LowPart89 band61LowPart90
private theorem band61LowPart88_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart88 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart89_ok,band61LowPart90_ok⟩

private def band61LowPart76 : Tree := .split .r band61LowPart77 band61LowPart88
private theorem band61LowPart76_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart76 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart77_ok,band61LowPart88_ok⟩

private def band61LowPart127 : Tree := centroidTree%
  "6"
private theorem band61LowPart127_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart127 ⟨⟨49/128,7/16⟩,⟨0,1/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart129 : Tree := centroidTree%
  "1"
private theorem band61LowPart129_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart129 ⟨⟨49/128,7/16⟩,⟨1/8,3/16⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart131 : Tree := centroidTree%
  "2 1 6 6 6 134343551 s s 6 134343493 s 134343487 s a a 6 6 134343603 a s 134343545 134343477 a 134343533 1 a s a s r a 1"
  "6 6 6 134343709 a 134343767 134343697 a s a s 134343661 134343593 a 134343651 134343581 a s 134343639 1 a 134343627 1 a s s 134343523 1 a 1 s 1"
  "s a a r s"
private theorem band61LowPart131_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart131 ⟨⟨49/128,105/256⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart132 : Tree := centroidTree%
  "1 134343429 1 a r 1 s 1 a 1 s 1 a 1 s"
private theorem band61LowPart132_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart132 ⟨⟨105/256,7/16⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart130 : Tree := .split .a band61LowPart131 band61LowPart132
private theorem band61LowPart130_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart130 ⟨⟨49/128,7/16⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart131_ok,band61LowPart132_ok⟩

private def band61LowPart128 : Tree := .split .r band61LowPart129 band61LowPart130
private theorem band61LowPart128_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart128 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart129_ok,band61LowPart130_ok⟩

private def band61LowPart126 : Tree := .split .r band61LowPart127 band61LowPart128
private theorem band61LowPart126_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart126 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart127_ok,band61LowPart128_ok⟩

private def band61LowPart137 : Tree := centroidTree%
  "2"
private theorem band61LowPart137_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart137 ⟨⟨49/128,203/512⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart139 : Tree := centroidTree%
  "6 6 6 134343551 s 6 134343551 s r s 6 134343493 s 6 134343493 s r 134343487 s a a 6 6 6 134343551 s 6 134343551 s r s 6"
  "134343493 s 6 134343493 s r 134343487 s a a r"
private theorem band61LowPart139_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart139 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart140 : Tree := centroidTree%
  "6 6 134343603 a 6 134343603 a r 6 134343603 a 6 134343603 a r r s 134343545 134343477 a 134343545 134343477 a r 134343533 134343465 a 134343533 134343465 a r s"
  "134343545 134343477 a 134343545 134343477 a r 134343533 134343465 a 134343533 134343465 a r s r a"
private theorem band61LowPart140_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart140 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart138 : Tree := .split .s band61LowPart139 band61LowPart140
private theorem band61LowPart138_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart138 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart139_ok,band61LowPart140_ok⟩

private def band61LowPart136 : Tree := .split .a band61LowPart137 band61LowPart138
private theorem band61LowPart136_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart136 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart137_ok,band61LowPart138_ok⟩

private def band61LowPart142 : Tree := centroidTree%
  "6 6 6 134343709 a 6 134343709 a r 6 134343709 a 6 134343709 a r r 134343767 134343697 a 134343767 134343697 a r 134343767 134343697 a 134343767 134343697 a r r"
  "s a s"
private theorem band61LowPart142_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart142 ⟨⟨49/128,203/512⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart144 : Tree := centroidTree%
  "134343661 134343593 a 134343661 134343593 a r 134343651 134343581 a 134343651 134343581 a r s 134343661 134343593 a 134343661 134343593 a r 134343651 134343581 a 134343651 134343581 a r s r 134343639"
  "134343569 a 134343639 134343569 a r 134343627 134343559 a 134343627 134343559 a r s 134343639 134343569 a 134343639 134343569 a r 134343627 134343559 a 134343627 134343559 a r s r s"
private theorem band61LowPart144_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart144 ⟨⟨203/512,413/1024⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart145 : Tree := centroidTree%
  "134343523 134343453 a 134343523 134343453 a r 134343511 134343441 a 134343511 134343441 a r s 134343523 134343453 a 134343523 134343453 a r 134343511 134343441 a 134343511 134343441 a r s r 134343519"
  "134343509 s 134343519 134343509 s r s"
private theorem band61LowPart145_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart145 ⟨⟨413/1024,105/256⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart143 : Tree := .split .a band61LowPart144 band61LowPart145
private theorem band61LowPart143_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart143 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart144_ok,band61LowPart145_ok⟩

private def band61LowPart141 : Tree := .split .a band61LowPart142 band61LowPart143
private theorem band61LowPart141_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart141 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart142_ok,band61LowPart143_ok⟩

private def band61LowPart135 : Tree := .split .s band61LowPart136 band61LowPart141
private theorem band61LowPart135_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart135 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart136_ok,band61LowPart141_ok⟩

private def band61LowPart149 : Tree := centroidTree%
  "134343429 134343361 a 134343429 134343361 a r 134343419 134343349 a 134343419 134343349 a r s 134343429 134343361 a 134343429 134343361 a r 134343419 134343349 a 134343419 134343349 a r s r 134343407"
  "134343337 a 134343407 134343337 a r 134343395 134343325 a 134343395 134343325 a r s 134343407 134343337 a 134343407 134343337 a r 134343395 134343325 a 134343395 134343325 a r s r s"
private theorem band61LowPart149_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart149 ⟨⟨105/256,427/1024⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart150 : Tree := centroidTree%
  "134343291 134343221 a 134343291 134343221 a r 134343279 134343209 a 134343279 134343209 a r s 134343291 134343221 a 134343291 134343221 a r 134343279 134343209 a 134343279 134343209 a r s r 134343287"
  "s"
private theorem band61LowPart150_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart150 ⟨⟨427/1024,217/512⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart148 : Tree := .split .a band61LowPart149 band61LowPart150
private theorem band61LowPart148_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart148 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart149_ok,band61LowPart150_ok⟩

private def band61LowPart151 : Tree := centroidTree%
  "134343171 134343031 a 134343171 134343031 a r 134343147 134343005 a 134343147 134343005 a r s"
private theorem band61LowPart151_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart151 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart147 : Tree := .split .a band61LowPart148 band61LowPart151
private theorem band61LowPart147_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart147 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart148_ok,band61LowPart151_ok⟩

private def band61LowPart152 : Tree := centroidTree%
  "134343403 134343263 a 134343403 134343263 a r 134343379 134343239 a 134343379 134343239 a r s 134343121 134342979 a 134343121 134342979 a r 134343097 134342955 a 134343097 134342955 a r s a"
private theorem band61LowPart152_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart152 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart146 : Tree := .split .s band61LowPart147 band61LowPart152
private theorem band61LowPart146_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart146 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart147_ok,band61LowPart152_ok⟩

private def band61LowPart134 : Tree := .split .a band61LowPart135 band61LowPart146
private theorem band61LowPart134_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart134 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart135_ok,band61LowPart146_ok⟩

private def band61LowPart155 : Tree := centroidTree%
  "2 6 6 6 134343551 s 134343557 r s 6 134343493 s 134343497 r 134343487 s a a 134343597 r 6 6 134343603 a 134343691 r s 134343545 134343477 a 134343565 r"
  "134343533 134343465 a 134343553 r s a 134343379 r s a"
private theorem band61LowPart155_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart155 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart156 : Tree := centroidTree%
  "6 6 6 134343709 a 134343797 r 134343767 134343697 a 134343785 r s a s 134343661 134343593 a 134343681 r 134343651 134343581 a 134343669 r s 134343639 134343569 a 134343659 r 134343627"
  "134343559 a 134343647 r s s 134343523 134343453 a 134343543 r 134343511 134343441 a 134343531 r s 134343519 134343509 s s a a 134343095 r"
private theorem band61LowPart156_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart156 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart154 : Tree := .split .s band61LowPart155 band61LowPart156
private theorem band61LowPart154_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart154 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart155_ok,band61LowPart156_ok⟩

private def band61LowPart158 : Tree := centroidTree%
  "134343429 134343361 a 134343429 134343361 a r 134343419 134343349 a 134343439 r s 134343451 r 134343407 134343337 a 134343427 r 134343395 134343325 a 134343415 r s 134343379 r s 134343291 134343221 a"
  "134343291 134343221 a r 134343279 134343209 a 134343299 r s 134343311 r 134343287 s a 134343171 134343031 a 134343213 r 134343147 134343005 a 134343187 r s a"
private theorem band61LowPart158_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart158 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart159 : Tree := centroidTree%
  "134343403 134343263 a 134343095 r 134343379 134343239 a 134342811 r s 134343121 134342979 a 134343095 r 134343097 134342955 a 134342811 r s a"
private theorem band61LowPart159_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart159 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart157 : Tree := .split .s band61LowPart158 band61LowPart159
private theorem band61LowPart157_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart157 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart158_ok,band61LowPart159_ok⟩

private def band61LowPart153 : Tree := .split .a band61LowPart154 band61LowPart157
private theorem band61LowPart153_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart153 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart154_ok,band61LowPart157_ok⟩

private def band61LowPart133 : Tree := .split .r band61LowPart134 band61LowPart153
private theorem band61LowPart133_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart133 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart134_ok,band61LowPart153_ok⟩

private def band61LowPart125 : Tree := .split .r band61LowPart126 band61LowPart133
private theorem band61LowPart125_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart125 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart126_ok,band61LowPart133_ok⟩

private def band61LowPart75 : Tree := .split .s band61LowPart76 band61LowPart125
private theorem band61LowPart75_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart75 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart76_ok,band61LowPart125_ok⟩

private def band61LowPart73 : Tree := .split .a band61LowPart74 band61LowPart75
private theorem band61LowPart73_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart73 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart74_ok,band61LowPart75_ok⟩

private def band61LowPart160 : Tree := centroidTree%
  "123003"
private theorem band61LowPart160_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart160 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart72 : Tree := .split .r band61LowPart73 band61LowPart160
private theorem band61LowPart72_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart72 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart73_ok,band61LowPart160_ok⟩

private def band61LowPart165 : Tree := centroidTree%
  "2"
private theorem band61LowPart165_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart165 ⟨⟨21/64,91/256⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart167 : Tree := centroidTree%
  "6"
private theorem band61LowPart167_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart167 ⟨⟨91/256,49/128⟩,⟨0,1/2⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart169 : Tree := centroidTree%
  "6 2 6 6 6 1 6 134344027 a r s s 1 6 134343921 a r 1 134343979 134343909 a r s 1 134343969 134343899 a r 134343977 s s a"
  "r a r"
private theorem band61LowPart169_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart169 ⟨⟨91/256,49/128⟩,⟨0,1/4⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart171 : Tree := centroidTree%
  "2 6 6 6 134344027 a 6 134344027 a r s 6 6 134344027 a 6 134344027 a r s r s 6 134343921 a 6 134343921 a r 134343979 134343909 a"
  "134343979 134343909 a r s 6 134343921 a 6 134343921 a r 134343979 134343909 a 134343979 134343909 a r s r 134343969 134343899 a 134343969 134343899 a r 134343977 s 134343969 134343899"
  "a 134343969 134343899 a r 134343977 s r s a a"
private theorem band61LowPart171_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart171 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart172 : Tree := centroidTree%
  "2 6 134344009 a 124241 r 134344161 s a"
private theorem band61LowPart172_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart172 ⟨⟨91/256,49/128⟩,⟨3/8,1/2⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart170 : Tree := .split .r band61LowPart171 band61LowPart172
private theorem band61LowPart170_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart170 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart171_ok,band61LowPart172_ok⟩

private def band61LowPart168 : Tree := .split .r band61LowPart169 band61LowPart170
private theorem band61LowPart168_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart168 ⟨⟨91/256,49/128⟩,⟨0,1/2⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart169_ok,band61LowPart170_ok⟩

private def band61LowPart166 : Tree := .split .s band61LowPart167 band61LowPart168
private theorem band61LowPart166_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart166 ⟨⟨91/256,49/128⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart167_ok,band61LowPart168_ok⟩

private def band61LowPart164 : Tree := .split .a band61LowPart165 band61LowPart166
private theorem band61LowPart164_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart164 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart165_ok,band61LowPart166_ok⟩

private def band61LowPart174 : Tree := centroidTree%
  "6 6 1 2 6 1 6 134344135 a r 134344213 s s a 1 134344087 134344017 a r 134344095 s 134344085 s 134343967 a a 6 134344331 s 134344321 s 134344203"
  "134344183 s a 134344065 1 a 1 s a s r r a"
private theorem band61LowPart174_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart174 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart176 : Tree := centroidTree%
  "6"
private theorem band61LowPart176_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart176 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart178 : Tree := centroidTree%
  "2 6 6 134344135 a 6 134344135 a r 134344213 s 6 134344135 a 6 134344135 a r 134344213 s r s a 134344087 134344017 a 134344087 134344017 a r 134344095 s"
  "134344087 134344017 a 134344087 134344017 a r 134344095 s r 134344085 s 134343967 134343947 s a a 134344481 r"
private theorem band61LowPart178_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart178 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart179 : Tree := centroidTree%
  "6 134344331 s 6 134344331 s r 134344321 s 134344327 r 134344203 134344183 s 134344203 r a 134344065 134343927 a 134344065 134343927 a r 134344045 134343905 a 134344045 134343905 a r s"
  "134344101 r a"
private theorem band61LowPart179_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart179 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart177 : Tree := .split .s band61LowPart178 band61LowPart179
private theorem band61LowPart177_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart177 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart178_ok,band61LowPart179_ok⟩

private def band61LowPart175 : Tree := .split .a band61LowPart176 band61LowPart177
private theorem band61LowPart175_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart175 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart176_ok,band61LowPart177_ok⟩

private def band61LowPart173 : Tree := .split .r band61LowPart174 band61LowPart175
private theorem band61LowPart173_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart173 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart174_ok,band61LowPart175_ok⟩

private def band61LowPart163 : Tree := .split .s band61LowPart164 band61LowPart173
private theorem band61LowPart163_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart163 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart164_ok,band61LowPart173_ok⟩

private def band61LowPart181 : Tree := centroidTree%
  "6 6 1 6 6 134343813 a s 134343873 134343803 a 134343861 134343793 a s s 134343755 134343687 a 134343745 1 a s 134343753 1 s s a 134343871 134343859 s 1"
  "s 1 a s r r 1 a r 1 a 1 1 a s"
private theorem band61LowPart181_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart181 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart188 : Tree := centroidTree%
  "6 6 134343813 a 6 134343813 a r s 6 6 134343813 a 6 134343813 a r s r 134343873 134343803 a 134343873 134343803 a r 134343861 134343793 a 134343861 134343793 a"
  "r s 134343873 134343803 a 134343873 134343803 a r 134343861 134343793 a 134343861 134343793 a r s r s"
private theorem band61LowPart188_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart188 ⟨⟨49/128,399/1024⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart189 : Tree := centroidTree%
  "134343755 134343687 a 134343755 134343687 a r 134343745 134343675 a 134343745 134343675 a r s 134343755 134343687 a 134343755 134343687 a r 134343745 134343675 a 134343745 134343675 a r s r 134343753"
  "134343743 s 134343753 134343743 s r s"
private theorem band61LowPart189_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart189 ⟨⟨399/1024,203/512⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart187 : Tree := .split .a band61LowPart188 band61LowPart189
private theorem band61LowPart187_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart187 ⟨⟨49/128,203/512⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart188_ok,band61LowPart189_ok⟩

private def band61LowPart190 : Tree := centroidTree%
  "134343637 134343625 s 134343637 134343625 s r 134343613 s 134343497 a"
private theorem band61LowPart190_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart190 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart186 : Tree := .split .a band61LowPart187 band61LowPart190
private theorem band61LowPart186_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart186 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart187_ok,band61LowPart190_ok⟩

private def band61LowPart191 : Tree := centroidTree%
  "134343871 134343859 s 134343871 134343859 s r 134343849 s 134343731 a 134343591 134343451 a 134343591 134343451 a r 134343569 134343427 a 134343569 134343427 a r s a"
private theorem band61LowPart191_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart191 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart185 : Tree := .split .s band61LowPart186 band61LowPart191
private theorem band61LowPart185_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart185 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart186_ok,band61LowPart191_ok⟩

private def band61LowPart192 : Tree := centroidTree%
  "134343357 134343215 a 134343357 134343215 a r 134343333 134343191 a 134343333 134343191 a r s 134343309 134343167 a 134343309 134343167 a r 134343327 s s 134343073 134342929 a 134343073 134342929 a r"
  "134343089 s 134343065 s a"
private theorem band61LowPart192_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart192 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart184 : Tree := .split .a band61LowPart185 band61LowPart192
private theorem band61LowPart184_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart184 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart185_ok,band61LowPart192_ok⟩

private def band61LowPart193 : Tree := centroidTree%
  "134343829 134343689 a 134343829 134343689 a r 134343807 134343667 a 134343807 134343667 a r s 134343785 134343645 a 134343785 134343645 a r 134343803 s s 134343547 134343405 a 134343547 134343405 a r"
  "134343565 s 134343543 s a 134343303 134343015 a 134343257 134342967 a s a"
private theorem band61LowPart193_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart193 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart183 : Tree := .split .s band61LowPart184 band61LowPart193
private theorem band61LowPart183_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart183 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart184_ok,band61LowPart193_ok⟩

private def band61LowPart195 : Tree := centroidTree%
  "6 6 134343813 a 134343901 r s 134343873 134343803 a 134343891 r 134343861 134343793 a 134343881 r s s 134343755 134343687 a 134343775 r 134343745 134343675 a 134343763 r s 134343753 134343743"
  "s s a 134343637 134343625 s 134343613 s 134343497 a a 134343871 134343731 a 134343887 s 134343591 134343451 a 134343609 s a s 134343357 134343215 a 134343333 134343191 a s 134343309 134343167"
  "a 134343327 s s 134343073 134342929 a 134343089 s 134343065 s a a 134342525 r"
private theorem band61LowPart195_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart195 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart196 : Tree := centroidTree%
  "134343941 134343383 a"
private theorem band61LowPart196_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart196 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart194 : Tree := .split .s band61LowPart195 band61LowPart196
private theorem band61LowPart194_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart194 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart195_ok,band61LowPart196_ok⟩

private def band61LowPart182 : Tree := .split .r band61LowPart183 band61LowPart194
private theorem band61LowPart182_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart182 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart183_ok,band61LowPart194_ok⟩

private def band61LowPart180 : Tree := .split .r band61LowPart181 band61LowPart182
private theorem band61LowPart180_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart180 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart181_ok,band61LowPart182_ok⟩

private def band61LowPart162 : Tree := .split .a band61LowPart163 band61LowPart180
private theorem band61LowPart162_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart162 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart163_ok,band61LowPart180_ok⟩

private def band61LowPart197 : Tree := centroidTree%
  "120697"
private theorem band61LowPart197_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart197 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart161 : Tree := .split .r band61LowPart162 band61LowPart197
private theorem band61LowPart161_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart161 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart162_ok,band61LowPart197_ok⟩

private def band61LowPart71 : Tree := .split .s band61LowPart72 band61LowPart161
private theorem band61LowPart71_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart71 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart72_ok,band61LowPart161_ok⟩

private def band61LowPart69 : Tree := .split .a band61LowPart70 band61LowPart71
private theorem band61LowPart69_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart69 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart70_ok,band61LowPart71_ok⟩

private def band61LowPart199 : Tree := centroidTree%
  "2 2 2 2 6 6 1 2 1961297 a r 1 1699037 1961325 a r s r s 6 2 1961297 a 136179331 r 1699037 1961325 a 136179357 r s 124377"
  "r s r a a s a 2 1044309 1044347 0 781733 1043867 a r s 135262115 r s 1437231 136179409 136179463 s 136179409 136179463 s r 136179567 s a a a"
  "s 118363 r"
private theorem band61LowPart199_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart199 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart203 : Tree := centroidTree%
  "6 1 2 2 134344439 a 134344557 134344421 a s a 6 2 136966063 a s 134344539 134344403 a 134344523 134344385 a s a s 134344303 134344165 a 134344283 1 a s"
  "1 a 1 1 a s a 136441257 134344641 a 136441285 134344625 a s 136441313 1 a 134344761 s s 134344505 1 a 1 s 1 s a 1 a s r"
  "r 1 a"
private theorem band61LowPart203_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart203 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart207 : Tree := centroidTree%
  "2 2 134344439 a 2 134344439 a r 134344557 134344421 a 134344557 134344421 a r s a 134343779 r 6 2 136966063 a 2 136966063 a r 125217 r s 134344539 134344403"
  "a 134344539 134344403 a r 134344523 134344385 a 134344523 134344385 a r s 125485 r a s"
private theorem band61LowPart207_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart207 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart208 : Tree := centroidTree%
  "134344303 134344165 a 134344303 134344165 a r 134344283 134344145 a 134344283 134344145 a r s 134343779 r 134344265 134344125 a 134344265 134344125 a r 134344247 134344107 a 134344247 134344107 a r s"
  "125485 r s 134344025 134343885 a 134344025 134343885 a r 134344005 134343865 a 134344005 134343865 a r s 134343779 r 134344023 s a"
private theorem band61LowPart208_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart208 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart206 : Tree := .split .a band61LowPart207 band61LowPart208
private theorem band61LowPart206_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart206 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart207_ok,band61LowPart208_ok⟩

private def band61LowPart209 : Tree := centroidTree%
  "136441257 134344641 a 136441257 134344641 a r 136441285 134344625 a 134344793 r s 124933 r 136441313 134344607 a 134344777 r 134344761 s 124377 r s 134344505 134344367 a 134344505 134344367 a r"
  "134344487 134344349 a 134344521 r s 124933 r 134344503 s a 134344263 134343983 a 124933 r 134344227 134343943 a 124377 r s a"
private theorem band61LowPart209_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart209 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart205 : Tree := .split .s band61LowPart206 band61LowPart209
private theorem band61LowPart205_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart205 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart206_ok,band61LowPart209_ok⟩

private def band61LowPart210 : Tree := centroidTree%
  "134343783 134343741 s 134343699 s 134343499 a 134343209 134342917 a 134343291 r 134343163 134342869 a 134343213 r s 134343199 s a"
private theorem band61LowPart210_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart210 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart204 : Tree := .split .a band61LowPart205 band61LowPart210
private theorem band61LowPart204_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart204 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart205_ok,band61LowPart210_ok⟩

private def band61LowPart202 : Tree := .split .r band61LowPart203 band61LowPart204
private theorem band61LowPart202_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart202 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart203_ok,band61LowPart204_ok⟩

private def band61LowPart211 : Tree := centroidTree%
  "118363"
private theorem band61LowPart211_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart211 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart201 : Tree := .split .r band61LowPart202 band61LowPart211
private theorem band61LowPart201_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart201 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart202_ok,band61LowPart211_ok⟩

private def band61LowPart212 : Tree := centroidTree%
  "1 1 a 134344743 134344711 s 134344679 s 134344469 a 134344189 134343905 a 123803 r 134344151 134343865 a 123241 r s 134344187 s a 134343693 134343107 a 134343611 134343015 a s a"
  "r 115965 r"
private theorem band61LowPart212_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart212 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart200 : Tree := .split .s band61LowPart201 band61LowPart212
private theorem band61LowPart200_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart200 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart201_ok,band61LowPart212_ok⟩

private def band61LowPart198 : Tree := .split .a band61LowPart199 band61LowPart200
private theorem band61LowPart198_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart198 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart199_ok,band61LowPart200_ok⟩

private def band61LowPart68 : Tree := .split .s band61LowPart69 band61LowPart198
private theorem band61LowPart68_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart68 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart69_ok,band61LowPart198_ok⟩

private def band61LowPart66 : Tree := .split .a band61LowPart67 band61LowPart68
private theorem band61LowPart66_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart66 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart67_ok,band61LowPart68_ok⟩

private def band61LowPart22 : Tree := .split .s band61LowPart23 band61LowPart66
private theorem band61LowPart22_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart22 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart23_ok,band61LowPart66_ok⟩

private def band61LowPart218 : Tree := centroidTree%
  "121543"
private theorem band61LowPart218_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart218 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart220 : Tree := centroidTree%
  "119823"
private theorem band61LowPart220_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart220 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart222 : Tree := centroidTree%
  "120689 1 121543 121117 121331 121543 134339271 a 121543 134339271 a r s 121331 121543 134339271 a 121543 134339271 a r s r 134339059 134339059 a 134339059 134339059 a r 134339271 134339271"
  "a 134339271 134339271 a r s 134339059 134339059 a 134339059 134339059 a r 134339271 134339271 a 134339271 134339271 a r s r a s a r s"
private theorem band61LowPart222_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart222 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart224 : Tree := centroidTree%
  "1 120689 120257 120473 134338201 a 120473 134338201 a r 134338417 s 120473 134338201 a 120473 134338201 a r 134338417 s r s 120041 134337985 s 120041 134337985 s r 134338417 s"
  "a a r"
private theorem band61LowPart224_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart224 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨25/32,51/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart225 : Tree := centroidTree%
  "1 120903 134338845 134338845 a 134338845 134338845 a r s 120903 134338845 134338845 a 134338845 134338845 a r s r 134339059 134339271 s 134339059 134339271 s r s 134338631 134338845 s 134338631"
  "134338845 s r 134339271 s a 134338845 134338845 a 134338845 134338845 a r 134339271 134339271 a 134339271 134339271 a r s a r"
private theorem band61LowPart225_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart225 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨51/64,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart223 : Tree := .split .s band61LowPart224 band61LowPart225
private theorem band61LowPart223_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart223 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart224_ok,band61LowPart225_ok⟩

private def band61LowPart221 : Tree := .split .a band61LowPart222 band61LowPart223
private theorem band61LowPart221_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart221 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart222_ok,band61LowPart223_ok⟩

private def band61LowPart219 : Tree := .split .s band61LowPart220 band61LowPart221
private theorem band61LowPart219_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart219 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart220_ok,band61LowPart221_ok⟩

private def band61LowPart217 : Tree := .split .a band61LowPart218 band61LowPart219
private theorem band61LowPart217_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart217 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart218_ok,band61LowPart219_ok⟩

private def band61LowPart229 : Tree := centroidTree%
  "122389 6 122807 6 123223 1 a r 123223 123015 123223 123119 123223 134340951 a 123223 134340951 a r s 123119 123223 134340951 a 123223 134340951 a r s r 123119 123223"
  "134340951 a 123223 134340951 a r s 123119 123223 134340951 a 134340951 r s r r a s a r s a s"
private theorem band61LowPart229_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart229 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart231 : Tree := centroidTree%
  "122389 1 a 122389 121967 122389 122179 134340117 134340117 a 134340117 134340117 a r 134340117 134340117 a 134340117 134340117 a r r s a s a r"
private theorem band61LowPart231_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart231 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart233 : Tree := centroidTree%
  "1"
private theorem band61LowPart233_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart233 ⟨⟨63/128,35/64⟩,⟨0,1/4⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart236 : Tree := centroidTree%
  "122807 122599 122807 122703 134340431 a 122703 134340431 a r 134340535 s 122703 134340431 a 122703 134340431 a r 134340535 s r 122703 134340431 a 122703 134340431 a r 134340535 s 122703"
  "134340431 a 122703 134340431 a r 134340535 s r r a s a"
private theorem band61LowPart236_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart236 ⟨⟨63/128,133/256⟩,⟨1/4,1/2⟩,⟨53/64,107/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart239 : Tree := centroidTree%
  "123015 123119 134340847 a 123119 134340847 a r 134340951 134340951 a 134340951 134340951 a r s 123119 134340847 a 123119 134340847 a r 134340951 134340951 a 134340951 134340951 a r s r"
  "s 122911 134340743 134340743 a 134340743 134340743 a r s 122911 134340743 134340743 a 134340743 134340743 a r s r 134340847 134340847 a 134340847 134340847 a r 134340951 s 134340847 134340847 a"
  "134340847 134340847 a r 134340951 s r s a"
private theorem band61LowPart239_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart239 ⟨⟨63/128,259/512⟩,⟨1/4,3/8⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart240 : Tree := centroidTree%
  "134340639 134340639 a 134340639 134340639 a r 134340743 s 134340639 134340639 a 134340639 134340639 a r 134340743 s r 134340951 s 134340743 134340951 s a"
private theorem band61LowPart240_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart240 ⟨⟨259/512,133/256⟩,⟨1/4,3/8⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart238 : Tree := .split .a band61LowPart239 band61LowPart240
private theorem band61LowPart238_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart238 ⟨⟨63/128,133/256⟩,⟨1/4,3/8⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart239_ok,band61LowPart240_ok⟩

private def band61LowPart242 : Tree := centroidTree%
  "123015 123119 134340847 a 123119 134340847 a r 134340951 134340951 a 134340951 134340951 a r s 123119 134340847 a 134340847 r 134340951 134340951 a 134340951 r s r s 122911 134340743 134340743"
  "a 134340743 134340743 a r s 122911 134340743 134340743 a 134340743 134340743 a r s r 134340847 134340847 a 134340847 134340847 a r 134340951 s 134340847 134340847 a 134340847 134340847 a r"
  "134340951 s r s a"
private theorem band61LowPart242_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart242 ⟨⟨63/128,259/512⟩,⟨3/8,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart243 : Tree := centroidTree%
  "134340639 134340639 a 134340639 134340639 a r 134340743 s 134340639 134340639 a 134340639 134340639 a r 134340743 s r 134340951 s 134340743 134340951 s a"
private theorem band61LowPart243_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart243 ⟨⟨259/512,133/256⟩,⟨3/8,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart241 : Tree := .split .a band61LowPart242 band61LowPart243
private theorem band61LowPart241_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart241 ⟨⟨63/128,133/256⟩,⟨3/8,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart242_ok,band61LowPart243_ok⟩

private def band61LowPart237 : Tree := .split .r band61LowPart238 band61LowPart241
private theorem band61LowPart237_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart237 ⟨⟨63/128,133/256⟩,⟨1/4,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart238_ok,band61LowPart241_ok⟩

private def band61LowPart235 : Tree := .split .s band61LowPart236 band61LowPart237
private theorem band61LowPart235_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart235 ⟨⟨63/128,133/256⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart236_ok,band61LowPart237_ok⟩

private def band61LowPart245 : Tree := centroidTree%
  "122493 134340327 s 122493 134340327 s r 134340535 s 122493 134340327 s 122493 134340327 s r 134340535 s r 134340327 134340535 s 134340327 134340535 s r a 134340327 134340327 a 134340327 134340327"
  "a r 134340535 134340535 a 134340535 134340535 a r s 134340327 134340327 a 134340327 134340327 a r 134340535 134340535 a 134340535 134340535 a r s r a"
private theorem band61LowPart245_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart245 ⟨⟨133/256,35/64⟩,⟨1/4,1/2⟩,⟨53/64,107/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart246 : Tree := centroidTree%
  "134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s 134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s r 134340743"
  "134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s 134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s r a"
private theorem band61LowPart246_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart246 ⟨⟨133/256,35/64⟩,⟨1/4,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart244 : Tree := .split .s band61LowPart245 band61LowPart246
private theorem band61LowPart244_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart244 ⟨⟨133/256,35/64⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart245_ok,band61LowPart246_ok⟩

private def band61LowPart234 : Tree := .split .a band61LowPart235 band61LowPart244
private theorem band61LowPart234_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart234 ⟨⟨63/128,35/64⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart235_ok,band61LowPart244_ok⟩

private def band61LowPart232 : Tree := .split .r band61LowPart233 band61LowPart234
private theorem band61LowPart232_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart232 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart233_ok,band61LowPart234_ok⟩

private def band61LowPart230 : Tree := .split .s band61LowPart231 band61LowPart232
private theorem band61LowPart230_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart230 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart231_ok,band61LowPart232_ok⟩

private def band61LowPart228 : Tree := .split .a band61LowPart229 band61LowPart230
private theorem band61LowPart228_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart228 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart229_ok,band61LowPart230_ok⟩

private def band61LowPart250 : Tree := centroidTree%
  "6"
private theorem band61LowPart250_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart250 ⟨⟨7/16,63/128⟩,⟨0,1/8⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart252 : Tree := centroidTree%
  "1"
private theorem band61LowPart252_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart252 ⟨⟨7/16,63/128⟩,⟨1/8,3/16⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart254 : Tree := centroidTree%
  "123637 1 6 6 123945 6 1 6 134341777 a r s 1 a s a s 123739 123843 1 a s 1 a 1 1 a s a r s 123431"
  "1 s 1 s 1 a a"
private theorem band61LowPart254_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart254 ⟨⟨7/16,63/128⟩,⟨3/16,1/4⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart255 : Tree := centroidTree%
  "1 1 6 6 6 134341981 1 a s a s 6 1 a 134341879 1 a s 1 a 1 s a 1 6 6 134342083 a s 134342033 1 a"
  "1 s a 6 1 a 134342185 1 a s 1 a s r 1 a s r r 1 1 a 1 s s 1 a 1 a"
private theorem band61LowPart255_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart255 ⟨⟨7/16,63/128⟩,⟨3/16,1/4⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart253 : Tree := .split .s band61LowPart254 band61LowPart255
private theorem band61LowPart253_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart253 ⟨⟨7/16,63/128⟩,⟨3/16,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart254_ok,band61LowPart255_ok⟩

private def band61LowPart251 : Tree := .split .r band61LowPart252 band61LowPart253
private theorem band61LowPart251_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart251 ⟨⟨7/16,63/128⟩,⟨1/8,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart252_ok,band61LowPart253_ok⟩

private def band61LowPart249 : Tree := .split .r band61LowPart250 band61LowPart251
private theorem band61LowPart249_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart249 ⟨⟨7/16,63/128⟩,⟨0,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart250_ok,band61LowPart251_ok⟩

private def band61LowPart259 : Tree := centroidTree%
  "123637"
private theorem band61LowPart259_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart259 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart262 : Tree := centroidTree%
  "6"
private theorem band61LowPart262_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart262 ⟨⟨7/16,231/512⟩,⟨1/4,1/2⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart264 : Tree := centroidTree%
  "6"
private theorem band61LowPart264_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart264 ⟨⟨7/16,455/1024⟩,⟨1/4,1/2⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart267 : Tree := centroidTree%
  "123945 6 6 134341777 a 6 134341777 a r 6 134341777 a 6 134341777 a r r s 123997 134341725 a 123997 134341725 a r 123997 134341725 a 123997 134341725 a r"
  "r 134341777 134341777 a 134341777 134341777 a r 134341777 134341777 a 134341777 134341777 a r r s a s"
private theorem band61LowPart267_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart267 ⟨⟨455/1024,231/512⟩,⟨1/4,5/16⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart268 : Tree := centroidTree%
  "123945 6 6 134341777 a 6 134341777 a r 6 134341777 a 6 134341777 a r r s 123997 134341725 a 123997 134341725 a r 123997 134341725 a 123997 134341725 a r"
  "r 134341777 134341777 a 134341777 134341777 a r 134341777 134341777 a 134341777 134341777 a r r s a s"
private theorem band61LowPart268_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart268 ⟨⟨455/1024,231/512⟩,⟨5/16,3/8⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart266 : Tree := .split .r band61LowPart267 band61LowPart268
private theorem band61LowPart266_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart266 ⟨⟨455/1024,231/512⟩,⟨1/4,3/8⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart267_ok,band61LowPart268_ok⟩

private def band61LowPart269 : Tree := centroidTree%
  "123945 6 6 134341777 6 134341777 s r s 6 6 134341777 s 6 134341777 s r s r a 123997 134341725 a 123997 134341725 a r 123997 134341725 a 123997 134341725"
  "a r r 134341777 134341777 a 134341777 134341777 a r 134341777 134341777 a 134341777 134341777 a r r s a s 123945 6 6 6 134341777 s 134341777 r s a 123997"
  "134341725 a 134341725 r 134341777 134341777 a 134341777 r s a 134341777 r s r"
private theorem band61LowPart269_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart269 ⟨⟨455/1024,231/512⟩,⟨3/8,1/2⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart265 : Tree := .split .r band61LowPart266 band61LowPart269
private theorem band61LowPart265_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart265 ⟨⟨455/1024,231/512⟩,⟨1/4,1/2⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart266_ok,band61LowPart269_ok⟩

private def band61LowPart263 : Tree := .split .a band61LowPart264 band61LowPart265
private theorem band61LowPart263_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart263 ⟨⟨7/16,231/512⟩,⟨1/4,1/2⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart264_ok,band61LowPart265_ok⟩

private def band61LowPart261 : Tree := .split .s band61LowPart262 band61LowPart263
private theorem band61LowPart261_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart261 ⟨⟨7/16,231/512⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart262_ok,band61LowPart263_ok⟩

private def band61LowPart273 : Tree := centroidTree%
  "123739 123843 123791 123843 134341571 a 123843 134341571 a r s 123791 123843 134341571 a 123843 134341571 a r s r 123791 123843 134341571 a 123843 134341571 a r s 123791 123843"
  "134341571 a 123843 134341571 a r s r r a s"
private theorem band61LowPart273_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart273 ⟨⟨231/512,469/1024⟩,⟨1/4,3/8⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart275 : Tree := centroidTree%
  "123739 123791 134341519 a 123791 134341519 a r 134341571 134341571 a 134341571 134341571 a r s 123791 134341519 a 123791 134341519 a r 134341571 134341571 a 134341571 134341571 a r s r"
  "123791 134341519 a 123791 134341519 a r 134341571 134341571 a 134341571 134341571 a r s 123791 134341519 a 123791 134341519 a r 134341571 134341571 a 134341571 134341571 a r s r r"
  "s"
private theorem band61LowPart275_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart275 ⟨⟨469/1024,945/2048⟩,⟨1/4,3/8⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart276 : Tree := centroidTree%
  "123689 123739 134341467 a 123739 134341467 a r s 123689 123739 134341467 a 123739 134341467 a r s r 134341519 134341519 a 134341519 134341519 a r 134341571 s 134341519 134341519 a 134341519"
  "134341519 a r 134341571 s r s 123689 123739 134341467 a 123739 134341467 a r s 123689 123739 134341467 a 123739 134341467 a r s r 134341519 134341519 a 134341519 134341519 a"
  "r 134341571 s 134341519 134341519 a 134341519 134341519 a r 134341571 s r s r"
private theorem band61LowPart276_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart276 ⟨⟨945/2048,119/256⟩,⟨1/4,3/8⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart274 : Tree := .split .a band61LowPart275 band61LowPart276
private theorem band61LowPart274_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart274 ⟨⟨469/1024,119/256⟩,⟨1/4,3/8⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart275_ok,band61LowPart276_ok⟩

private def band61LowPart272 : Tree := .split .a band61LowPart273 band61LowPart274
private theorem band61LowPart272_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart272 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart273_ok,band61LowPart274_ok⟩

private def band61LowPart279 : Tree := centroidTree%
  "134341673 134341777 s 123895 134341673 s 123895 134341673 s r 134341777 s a 134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s 134341623 134341623 a 134341623"
  "134341623 a r 134341673 134341673 a 134341673 134341673 a r s r 134341725 134341725 a 134341725 134341725 a r 134341777 s 134341725 134341725 a 134341725 134341725 a r 134341777 s r s"
  "a"
private theorem band61LowPart279_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart279 ⟨⟨231/512,469/1024⟩,⟨1/4,5/16⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart280 : Tree := centroidTree%
  "134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s 134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s r 134341777"
  "s 134341673 134341777 s a"
private theorem band61LowPart280_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart280 ⟨⟨469/1024,119/256⟩,⟨1/4,5/16⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart278 : Tree := .split .a band61LowPart279 band61LowPart280
private theorem band61LowPart278_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart278 ⟨⟨231/512,119/256⟩,⟨1/4,5/16⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart279_ok,band61LowPart280_ok⟩

private def band61LowPart282 : Tree := centroidTree%
  "134341673 134341777 s 123895 134341673 s 123895 134341673 s r 134341777 s a 134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s 134341623 134341623 a 134341623"
  "134341623 a r 134341673 134341673 a 134341673 134341673 a r s r 134341725 134341725 a 134341725 134341725 a r 134341777 s 134341725 134341725 a 134341725 134341725 a r 134341777 s r s"
  "a"
private theorem band61LowPart282_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart282 ⟨⟨231/512,469/1024⟩,⟨5/16,3/8⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart283 : Tree := centroidTree%
  "134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s 134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s r 134341777"
  "s 134341673 134341777 s a"
private theorem band61LowPart283_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart283 ⟨⟨469/1024,119/256⟩,⟨5/16,3/8⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart281 : Tree := .split .a band61LowPart282 band61LowPart283
private theorem band61LowPart281_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart281 ⟨⟨231/512,119/256⟩,⟨5/16,3/8⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart282_ok,band61LowPart283_ok⟩

private def band61LowPart277 : Tree := .split .r band61LowPart278 band61LowPart281
private theorem band61LowPart277_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart277 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart278_ok,band61LowPart281_ok⟩

private def band61LowPart271 : Tree := .split .s band61LowPart272 band61LowPart277
private theorem band61LowPart271_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart271 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart272_ok,band61LowPart277_ok⟩

private def band61LowPart287 : Tree := centroidTree%
  "123739 123843 123791 123843 134341571 a 123843 134341571 a r s 123791 123843 134341571 a 123843 134341571 a r s r a s"
private theorem band61LowPart287_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart287 ⟨⟨231/512,469/1024⟩,⟨3/8,7/16⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart288 : Tree := centroidTree%
  "123739 123791 134341519 a 123791 134341519 a r 134341571 134341571 a 134341571 134341571 a r s 123791 134341519 a 123791 134341519 a r 134341571 134341571 a 134341571 134341571 a r s r"
  "s 123689 123739 134341467 a 123739 134341467 a r s 123689 123739 134341467 a 123739 134341467 a r s r 134341519 134341519 a 134341519 134341519 a r 134341571 s 134341519 134341519 a"
  "134341519 134341519 a r 134341571 s r s a"
private theorem band61LowPart288_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart288 ⟨⟨469/1024,119/256⟩,⟨3/8,7/16⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart286 : Tree := .split .a band61LowPart287 band61LowPart288
private theorem band61LowPart286_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart286 ⟨⟨231/512,119/256⟩,⟨3/8,7/16⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart287_ok,band61LowPart288_ok⟩

private def band61LowPart290 : Tree := centroidTree%
  "134341673 134341777 s 123895 134341673 s 123895 134341673 s r 134341777 s a 134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s 134341623 134341623 a 134341623"
  "134341623 a r 134341673 134341673 a 134341673 134341673 a r s r 134341725 134341725 a 134341725 134341725 a r 134341777 s 134341725 134341725 a 134341725 134341725 a r 134341777 s r s"
  "a"
private theorem band61LowPart290_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart290 ⟨⟨231/512,469/1024⟩,⟨3/8,7/16⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart291 : Tree := centroidTree%
  "134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s 134341623 134341623 a 134341623 134341623 a r 134341673 134341673 a 134341673 134341673 a r s r 134341777"
  "s 134341673 134341777 s a"
private theorem band61LowPart291_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart291 ⟨⟨469/1024,119/256⟩,⟨3/8,7/16⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart289 : Tree := .split .a band61LowPart290 band61LowPart291
private theorem band61LowPart289_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart289 ⟨⟨231/512,119/256⟩,⟨3/8,7/16⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart290_ok,band61LowPart291_ok⟩

private def band61LowPart285 : Tree := .split .s band61LowPart286 band61LowPart289
private theorem band61LowPart285_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart285 ⟨⟨231/512,119/256⟩,⟨3/8,7/16⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart286_ok,band61LowPart289_ok⟩

private def band61LowPart293 : Tree := centroidTree%
  "123739 123843 123791 123843 134341571 a 134341571 r s 134341571 r a s 123739 123791 134341519 a 134341519 r 134341571 134341571 a 134341571 r s 134341571 r s 123689 123739 134341467 a"
  "134341467 r s 134341467 r 134341519 134341519 a 134341519 r 134341571 s 134341571 r s a a"
private theorem band61LowPart293_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart293 ⟨⟨231/512,119/256⟩,⟨7/16,1/2⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart294 : Tree := centroidTree%
  "134341673 134341777 s 123895 134341673 s 134341777 s a 134341623 134341623 a 134341623 r 134341673 134341673 a 134341673 r s 134341725 134341725 a 134341725 r 134341777 s s a 134341623 134341623 a"
  "134341623 r 134341673 134341673 a 134341673 r s 134341777 s 134341673 134341777 s a a 134341777 r"
private theorem band61LowPart294_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart294 ⟨⟨231/512,119/256⟩,⟨7/16,1/2⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart292 : Tree := .split .s band61LowPart293 band61LowPart294
private theorem band61LowPart292_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart292 ⟨⟨231/512,119/256⟩,⟨7/16,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart293_ok,band61LowPart294_ok⟩

private def band61LowPart284 : Tree := .split .r band61LowPart285 band61LowPart292
private theorem band61LowPart284_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart284 ⟨⟨231/512,119/256⟩,⟨3/8,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart285_ok,band61LowPart292_ok⟩

private def band61LowPart270 : Tree := .split .r band61LowPart271 band61LowPart284
private theorem band61LowPart270_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart270 ⟨⟨231/512,119/256⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart271_ok,band61LowPart284_ok⟩

private def band61LowPart260 : Tree := .split .a band61LowPart261 band61LowPart270
private theorem band61LowPart260_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart260 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart261_ok,band61LowPart270_ok⟩

private def band61LowPart258 : Tree := .split .s band61LowPart259 band61LowPart260
private theorem band61LowPart258_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart258 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart259_ok,band61LowPart260_ok⟩

private def band61LowPart298 : Tree := centroidTree%
  "123431 123533 123637 134341313 134341365 s 134341313 134341365 s r 134341313 134341365 s 134341313 134341365 s r r a s 123483 134341261 s 123483 134341261 s r 134341365 s 123483 134341261 s"
  "123483 134341261 s r 134341365 s r 134341261 134341365 s 134341261 134341365 s r a a s"
private theorem band61LowPart298_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart298 ⟨⟨119/256,245/512⟩,⟨1/4,3/8⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart299 : Tree := centroidTree%
  "123431 123533 123637 134341313 134341365 s 134341313 134341365 s r a s 123483 134341261 s 123483 134341261 s r 134341365 s 134341261 134341365 s a a 123533 123637 134341313 134341365 s 134341365"
  "r a s 123483 134341261 s 134341261 r 134341365 s 134341261 134341365 s a a r s"
private theorem band61LowPart299_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart299 ⟨⟨119/256,245/512⟩,⟨3/8,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart297 : Tree := .split .r band61LowPart298 band61LowPart299
private theorem band61LowPart297_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart297 ⟨⟨119/256,245/512⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart298_ok,band61LowPart299_ok⟩

private def band61LowPart302 : Tree := centroidTree%
  "123327 134341055 a 123327 134341055 a r 123327 134341055 a 123327 134341055 a r r 123327 134341055 a 123327 134341055 a r 123327 134341055 a 134341055 r r r 134341159 134341159 a"
  "134341159 134341159 a r 134341159 134341159 a 134341159 134341159 a r r 134341159 134341159 a 134341159 134341159 a r 134341159 134341159 a 134341159 r r r s"
private theorem band61LowPart302_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart302 ⟨⟨245/512,497/1024⟩,⟨1/4,1/2⟩,⟨27/32,217/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart303 : Tree := centroidTree%
  "134341261 134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s 134341261 134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s r 134341261"
  "134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s 134341261 134341261 a 134341261 r 134341365 134341365 a 134341365 r s r r"
private theorem band61LowPart303_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart303 ⟨⟨245/512,497/1024⟩,⟨1/4,1/2⟩,⟨217/256,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart301 : Tree := .split .s band61LowPart302 band61LowPart303
private theorem band61LowPart301_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart301 ⟨⟨245/512,497/1024⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart302_ok,band61LowPart303_ok⟩

private def band61LowPart305 : Tree := centroidTree%
  "134341055 134341055 a 134341055 134341055 a r 134341159 134341159 a 134341159 134341159 a r s 134341055 134341055 a 134341055 134341055 a r 134341159 134341159 a 134341159 134341159 a r s r 134341261"
  "134341261 a 134341261 134341261 a r 134341365 s 134341261 134341261 a 134341261 134341261 a r 134341365 s r s"
private theorem band61LowPart305_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart305 ⟨⟨497/1024,63/128⟩,⟨1/4,3/8⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart306 : Tree := centroidTree%
  "134341055 134341055 a 134341055 134341055 a r 134341159 134341159 a 134341159 134341159 a r s 134341055 134341055 a 134341055 r 134341159 134341159 a 134341159 r s r 134341261 134341261 a 134341261 134341261"
  "a r 134341365 s 134341261 134341261 a 134341261 r 134341365 s r s"
private theorem band61LowPart306_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart306 ⟨⟨497/1024,63/128⟩,⟨3/8,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart304 : Tree := .split .r band61LowPart305 band61LowPart306
private theorem band61LowPart304_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart304 ⟨⟨497/1024,63/128⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart305_ok,band61LowPart306_ok⟩

private def band61LowPart300 : Tree := .split .a band61LowPart301 band61LowPart304
private theorem band61LowPart300_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart300 ⟨⟨245/512,63/128⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart301_ok,band61LowPart304_ok⟩

private def band61LowPart296 : Tree := .split .a band61LowPart297 band61LowPart300
private theorem band61LowPart296_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart296 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart297_ok,band61LowPart300_ok⟩

private def band61LowPart310 : Tree := centroidTree%
  "134341417 134341467 s 134341417 134341467 s r 134341571 s 134341417 134341467 s 134341417 134341467 s r 134341571 s r 134341777 s 134341467 134341571 s 134341467 134341571 s r 134341777 s a"
private theorem band61LowPart310_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart310 ⟨⟨119/256,483/1024⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart311 : Tree := centroidTree%
  "134341467 134341467 a 134341467 134341467 a r 134341571 134341571 a 134341571 134341571 a r s 134341467 134341467 a 134341467 134341467 a r 134341571 134341571 a 134341571 134341571 a r s r 134341673"
  "134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777 a r s 134341673 134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777 a r s r s"
private theorem band61LowPart311_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart311 ⟨⟨483/1024,245/512⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart309 : Tree := .split .a band61LowPart310 band61LowPart311
private theorem band61LowPart309_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart309 ⟨⟨119/256,245/512⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart310_ok,band61LowPart311_ok⟩

private def band61LowPart312 : Tree := centroidTree%
  "134341467 134341467 a 134341467 134341467 a r 134341571 s 134341467 134341467 a 134341467 134341467 a r 134341571 s r 134341777 s 134341571 134341777 s a"
private theorem band61LowPart312_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart312 ⟨⟨245/512,63/128⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart308 : Tree := .split .a band61LowPart309 band61LowPart312
private theorem band61LowPart308_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart308 ⟨⟨119/256,63/128⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart309_ok,band61LowPart312_ok⟩

private def band61LowPart314 : Tree := centroidTree%
  "134341417 134341467 s 134341417 134341467 s r 134341571 s 134341777 s 134341467 134341571 s 134341777 s a 134341467 134341467 a 134341467 134341467 a r 134341571 134341571 a 134341571 134341571 a r s"
  "134341673 134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777 a r s s a 134341467 134341467 a 134341467 134341467 a r 134341571 s 134341777 s 134341571 134341777 s a"
  "a"
private theorem band61LowPart314_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart314 ⟨⟨119/256,63/128⟩,⟨3/8,7/16⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart315 : Tree := centroidTree%
  "134341417 134341467 s 134341467 r 134341571 s 134341467 134341571 s a 134341467 134341467 a 134341467 r 134341571 134341571 a 134341571 r s a 134341673 134341673 a 134341673 r 134341777 134341777 a 134341777"
  "r s 134341673 134341673 a 134341673 r 134341777 134341777 a 134341777 r s a s 134341467 134341467 a 134341467 r 134341571 s 134341777 s 134341571 134341777 s a a"
private theorem band61LowPart315_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart315 ⟨⟨119/256,63/128⟩,⟨7/16,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart313 : Tree := .split .r band61LowPart314 band61LowPart315
private theorem band61LowPart313_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart313 ⟨⟨119/256,63/128⟩,⟨3/8,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart314_ok,band61LowPart315_ok⟩

private def band61LowPart307 : Tree := .split .r band61LowPart308 band61LowPart313
private theorem band61LowPart307_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart307 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart308_ok,band61LowPart313_ok⟩

private def band61LowPart295 : Tree := .split .s band61LowPart296 band61LowPart307
private theorem band61LowPart295_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart295 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart296_ok,band61LowPart307_ok⟩

private def band61LowPart257 : Tree := .split .a band61LowPart258 band61LowPart295
private theorem band61LowPart257_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart257 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart258_ok,band61LowPart295_ok⟩

private def band61LowPart322 : Tree := centroidTree%
  "6 6 6 134341981 134341981 a 134341981 134341981 a r 134341981 134341981 a 134341981 134341981 a r r 134341981 134341981 a 134341981 134341981 a r 134341981 134341981 a 134341981 134341981 a r"
  "r r s a s"
private theorem band61LowPart322_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart322 ⟨⟨7/16,455/1024⟩,⟨1/4,3/8⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart324 : Tree := centroidTree%
  "6 134341879 s 6 134341879 s r 6 134341879 s 6 134341879 s r r 134341981 s 134341827 134341879 s 134341827 134341879 s r 134341981 s 134341827 134341879 s 134341827 134341879 s"
  "r 134341981 s r a"
private theorem band61LowPart324_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart324 ⟨⟨455/1024,917/2048⟩,⟨1/4,3/8⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart326 : Tree := centroidTree%
  "134341827 134341827 a 134341827 134341827 a r 134341879 134341879 a 134341879 134341879 a r s 134341827 134341827 a 134341827 134341827 a r 134341879 134341879 a 134341879 134341879 a r s r 134341827"
  "134341827 a 134341827 134341827 a r 134341879 134341879 a 134341879 134341879 a r s 134341827 134341827 a 134341827 134341827 a r 134341879 134341879 a 134341879 134341879 a r s r r"
private theorem band61LowPart326_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart326 ⟨⟨917/2048,231/512⟩,⟨1/4,3/8⟩,⟨55/64,441/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart327 : Tree := centroidTree%
  "134341929 134341929 a 134341929 134341929 a r 134341981 s 134341929 134341929 a 134341929 134341929 a r 134341981 s r 134341929 134341929 a 134341929 134341929 a r 134341981 s 134341929 134341929 a 134341929"
  "134341929 a r 134341981 s r r"
private theorem band61LowPart327_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart327 ⟨⟨917/2048,231/512⟩,⟨1/4,3/8⟩,⟨441/512,221/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart325 : Tree := .split .s band61LowPart326 band61LowPart327
private theorem band61LowPart325_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart325 ⟨⟨917/2048,231/512⟩,⟨1/4,3/8⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart326_ok,band61LowPart327_ok⟩

private def band61LowPart323 : Tree := .split .a band61LowPart324 band61LowPart325
private theorem band61LowPart323_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart323 ⟨⟨455/1024,231/512⟩,⟨1/4,3/8⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart324_ok,band61LowPart325_ok⟩

private def band61LowPart321 : Tree := .split .a band61LowPart322 band61LowPart323
private theorem band61LowPart321_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart321 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart322_ok,band61LowPart323_ok⟩

private def band61LowPart331 : Tree := centroidTree%
  "6 6 134342083 a 6 134342083 a r s 6 6 134342083 a 6 134342083 a r s r 6 134342135 a 6 134342135 a r 134342185 134342185 a 134342185 134342185 a"
  "r s 6 134342135 a 6 134342135 a r 134342185 134342185 a 134342185 134342185 a r s r s"
private theorem band61LowPart331_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart331 ⟨⟨7/16,903/2048⟩,⟨1/4,5/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart332 : Tree := centroidTree%
  "134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s 134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s r 134342135"
  "134342135 a 134342135 134342135 a r 134342185 s 134342135 134342135 a 134342135 134342135 a r 134342185 s r s"
private theorem band61LowPart332_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart332 ⟨⟨903/2048,455/1024⟩,⟨1/4,5/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart330 : Tree := .split .a band61LowPart331 band61LowPart332
private theorem band61LowPart330_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart330 ⟨⟨7/16,455/1024⟩,⟨1/4,5/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart331_ok,band61LowPart332_ok⟩

private def band61LowPart333 : Tree := centroidTree%
  "134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s 134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s r 134342185"
  "s 134342083 134342185 s a"
private theorem band61LowPart333_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart333 ⟨⟨455/1024,231/512⟩,⟨1/4,5/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart329 : Tree := .split .a band61LowPart330 band61LowPart333
private theorem band61LowPart329_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart329 ⟨⟨7/16,231/512⟩,⟨1/4,5/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart330_ok,band61LowPart333_ok⟩

private def band61LowPart336 : Tree := centroidTree%
  "6 6 134342083 a 6 134342083 a r s 6 6 134342083 a 6 134342083 a r s r 6 134342135 a 6 134342135 a r 134342185 134342185 a 134342185 134342185 a"
  "r s 6 134342135 a 6 134342135 a r 134342185 134342185 a 134342185 134342185 a r s r s"
private theorem band61LowPart336_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart336 ⟨⟨7/16,903/2048⟩,⟨5/16,3/8⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart337 : Tree := centroidTree%
  "134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s 134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s r 134342135"
  "134342135 a 134342135 134342135 a r 134342185 s 134342135 134342135 a 134342135 134342135 a r 134342185 s r s"
private theorem band61LowPart337_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart337 ⟨⟨903/2048,455/1024⟩,⟨5/16,3/8⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart335 : Tree := .split .a band61LowPart336 band61LowPart337
private theorem band61LowPart335_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart335 ⟨⟨7/16,455/1024⟩,⟨5/16,3/8⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart336_ok,band61LowPart337_ok⟩

private def band61LowPart338 : Tree := centroidTree%
  "134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s 134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s r 134342185"
  "s 134342083 134342185 s a"
private theorem band61LowPart338_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart338 ⟨⟨455/1024,231/512⟩,⟨5/16,3/8⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart334 : Tree := .split .a band61LowPart335 band61LowPart338
private theorem band61LowPart334_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart334 ⟨⟨7/16,231/512⟩,⟨5/16,3/8⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart335_ok,band61LowPart338_ok⟩

private def band61LowPart328 : Tree := .split .r band61LowPart329 band61LowPart334
private theorem band61LowPart328_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart328 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart329_ok,band61LowPart334_ok⟩

private def band61LowPart320 : Tree := .split .s band61LowPart321 band61LowPart328
private theorem band61LowPart320_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart320 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart321_ok,band61LowPart328_ok⟩

private def band61LowPart340 : Tree := centroidTree%
  "134341827 134341827 a 134341827 134341827 a r 134341879 s 134341827 134341827 a 134341827 134341827 a r 134341879 s r 134341929 134341981 s 134341929 134341981 s r s 134341827 134341827 a 134341827 134341827"
  "a r 134341879 s 134341827 134341827 a 134341827 134341827 a r 134341879 s r 134341929 134341981 s 134341929 134341981 s r s r 134342185 s 134341879 134341981 s 134341879 134341981 s r"
  "134342185 s a"
private theorem band61LowPart340_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart340 ⟨⟨231/512,469/1024⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart341 : Tree := centroidTree%
  "134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s r 134342083"
  "134342083 a 134342083 134342083 a r 134342185 134342185 a 134342185 134342185 a r s 134342083 134342083 a 134342083 134342083 a r 134342185 134342185 a 134342185 134342185 a r s r s"
private theorem band61LowPart341_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart341 ⟨⟨469/1024,119/256⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart339 : Tree := .split .a band61LowPart340 band61LowPart341
private theorem band61LowPart339_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart339 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart340_ok,band61LowPart341_ok⟩

private def band61LowPart319 : Tree := .split .a band61LowPart320 band61LowPart339
private theorem band61LowPart319_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart319 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart320_ok,band61LowPart339_ok⟩

private def band61LowPart346 : Tree := centroidTree%
  "6 6 6 134341981 134341981 a 134341981 134341981 a r 134341981 134341981 a 134341981 134341981 a r r s a s"
private theorem band61LowPart346_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart346 ⟨⟨7/16,455/1024⟩,⟨3/8,7/16⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart347 : Tree := centroidTree%
  "6 134341879 s 6 134341879 s r 134341981 s 134341827 134341879 s 134341827 134341879 s r 134341981 s a 134341827 134341827 a 134341827 134341827 a r 134341879 134341879 a 134341879 134341879 a"
  "r s 134341827 134341827 a 134341827 134341827 a r 134341879 134341879 a 134341879 134341879 a r s r 134341929 134341929 a 134341929 134341929 a r 134341981 s 134341929 134341929 a 134341929 134341929"
  "a r 134341981 s r s a"
private theorem band61LowPart347_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart347 ⟨⟨455/1024,231/512⟩,⟨3/8,7/16⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart345 : Tree := .split .a band61LowPart346 band61LowPart347
private theorem band61LowPart345_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart345 ⟨⟨7/16,231/512⟩,⟨3/8,7/16⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart346_ok,band61LowPart347_ok⟩

private def band61LowPart350 : Tree := centroidTree%
  "6 6 134342083 a 6 134342083 a r s 6 6 134342083 a 6 134342083 a r s r 6 134342135 a 6 134342135 a r 134342185 134342185 a 134342185 134342185 a"
  "r s 6 134342135 a 6 134342135 a r 134342185 134342185 a 134342185 134342185 a r s r s"
private theorem band61LowPart350_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart350 ⟨⟨7/16,903/2048⟩,⟨3/8,7/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart351 : Tree := centroidTree%
  "134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s 134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s r 134342135"
  "134342135 a 134342135 134342135 a r 134342185 s 134342135 134342135 a 134342135 134342135 a r 134342185 s r s"
private theorem band61LowPart351_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart351 ⟨⟨903/2048,455/1024⟩,⟨3/8,7/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart349 : Tree := .split .a band61LowPart350 band61LowPart351
private theorem band61LowPart349_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart349 ⟨⟨7/16,455/1024⟩,⟨3/8,7/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart350_ok,band61LowPart351_ok⟩

private def band61LowPart352 : Tree := centroidTree%
  "134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s 134342033 134342033 a 134342033 134342033 a r 134342083 134342083 a 134342083 134342083 a r s r 134342185"
  "s 134342083 134342185 s a"
private theorem band61LowPart352_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart352 ⟨⟨455/1024,231/512⟩,⟨3/8,7/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart348 : Tree := .split .a band61LowPart349 band61LowPart352
private theorem band61LowPart348_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart348 ⟨⟨7/16,231/512⟩,⟨3/8,7/16⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart349_ok,band61LowPart352_ok⟩

private def band61LowPart344 : Tree := .split .s band61LowPart345 band61LowPart348
private theorem band61LowPart344_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart344 ⟨⟨7/16,231/512⟩,⟨3/8,7/16⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart345_ok,band61LowPart348_ok⟩

private def band61LowPart353 : Tree := centroidTree%
  "134341827 134341827 a 134341827 134341827 a r 134341879 s 134341827 134341827 a 134341827 134341827 a r 134341879 s r 134341929 134341981 s 134341929 134341981 s r s 134342185 s 134341879 134341981 s"
  "134342185 s a 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134342083 134342083 a 134342083 134342083 a r 134342185 134342185 a 134342185 134342185 a r"
  "s s a"
private theorem band61LowPart353_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart353 ⟨⟨231/512,119/256⟩,⟨3/8,7/16⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart343 : Tree := .split .a band61LowPart344 band61LowPart353
private theorem band61LowPart343_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart343 ⟨⟨7/16,119/256⟩,⟨3/8,7/16⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart344_ok,band61LowPart353_ok⟩

private def band61LowPart357 : Tree := centroidTree%
  "6 6 6 134341981 134341981 a 134341981 r s a s 6 134341827 a 134341827 r 134341879 134341879 a 134341879 r s 134341827 134341827 a 134341827 r 134341879 134341879 a 134341879 r"
  "s a 134341929 134341929 a 134341929 r 134341981 134341981 a 134341981 r s 134341929 134341929 a 134341929 r 134341981 s a s a"
private theorem band61LowPart357_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart357 ⟨⟨7/16,231/512⟩,⟨7/16,15/32⟩,⟨55/64,221/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart358 : Tree := centroidTree%
  "6 6 134342083 a s 134342033 134342033 a 134342083 134342083 a s a 6 134342135 a 134342185 s 134342135 134342135 a 134342185 s a s 134342185 r 134342033 134342033 a 134342083 134342083"
  "a s 134342185 s 134342083 134342185 s a a 134342185 r"
private theorem band61LowPart358_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart358 ⟨⟨7/16,231/512⟩,⟨7/16,15/32⟩,⟨221/256,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart356 : Tree := .split .s band61LowPart357 band61LowPart358
private theorem band61LowPart356_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart356 ⟨⟨7/16,231/512⟩,⟨7/16,15/32⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart357_ok,band61LowPart358_ok⟩

private def band61LowPart359 : Tree := centroidTree%
  "134341827 134341827 a 134341827 r 134341879 s 134341929 134341981 s s 134341879 134341981 s a 134341879 134341879 a 134341981 134341981 a s a 134342083 134342083 a 134342185 134342185 a s 134342083 134342083"
  "a 134342185 134342185 a s a s"
private theorem band61LowPart359_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart359 ⟨⟨231/512,119/256⟩,⟨7/16,15/32⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart355 : Tree := .split .a band61LowPart356 band61LowPart359
private theorem band61LowPart355_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart355 ⟨⟨7/16,119/256⟩,⟨7/16,15/32⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart356_ok,band61LowPart359_ok⟩

private def band61LowPart360 : Tree := centroidTree%
  "134342185"
private theorem band61LowPart360_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart360 ⟨⟨7/16,119/256⟩,⟨15/32,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart354 : Tree := .split .r band61LowPart355 band61LowPart360
private theorem band61LowPart354_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart354 ⟨⟨7/16,119/256⟩,⟨7/16,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart355_ok,band61LowPart360_ok⟩

private def band61LowPart342 : Tree := .split .r band61LowPart343 band61LowPart354
private theorem band61LowPart342_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart342 ⟨⟨7/16,119/256⟩,⟨3/8,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart343_ok,band61LowPart354_ok⟩

private def band61LowPart318 : Tree := .split .r band61LowPart319 band61LowPart342
private theorem band61LowPart318_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart318 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart319_ok,band61LowPart342_ok⟩

private def band61LowPart366 : Tree := centroidTree%
  "134342237 134342237 a 134342237 134342237 a r 134342287 134342287 a 134342287 134342287 a r s 134342237 134342237 a 134342237 134342237 a r 134342287 134342287 a 134342287 134342287 a r s r 134342337"
  "134342389 s 134342337 134342389 s r s 134342237 134342237 a 134342237 134342237 a r 134342287 134342287 a 134342287 134342287 a r s 134342237 134342237 a 134342237 134342237 a r 134342287 134342287 a"
  "134342287 134342287 a r s r 134342337 134342389 s 134342337 134342389 s r s r"
private theorem band61LowPart366_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart366 ⟨⟨7/16,903/2048⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart367 : Tree := centroidTree%
  "134342287 134342389 s 134342287 134342389 s r"
private theorem band61LowPart367_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart367 ⟨⟨903/2048,455/1024⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart365 : Tree := .split .a band61LowPart366 band61LowPart367
private theorem band61LowPart365_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart365 ⟨⟨7/16,455/1024⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart366_ok,band61LowPart367_ok⟩

private def band61LowPart368 : Tree := centroidTree%
  "134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s 134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s r"
private theorem band61LowPart368_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart368 ⟨⟨455/1024,231/512⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart364 : Tree := .split .a band61LowPart365 band61LowPart368
private theorem band61LowPart364_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart364 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart365_ok,band61LowPart368_ok⟩

private def band61LowPart369 : Tree := centroidTree%
  "134342491 134342491 a 134342491 134342491 a r 134342491 134342491 a 134342491 134342491 a r r 134342591 134342591 a 134342591 134342591 a r 134342591 134342591 a 134342591 134342591 a r r s 134342491"
  "134342491 a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s 134342491 134342491 a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s r a"
private theorem band61LowPart369_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart369 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart363 : Tree := .split .s band61LowPart364 band61LowPart369
private theorem band61LowPart363_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart363 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart364_ok,band61LowPart369_ok⟩

private def band61LowPart370 : Tree := centroidTree%
  "134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s 134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s r 134342491"
  "134342591 s 134342491 134342591 s r s 134342287 134342389 s 134342287 134342389 s r 134342591 s a"
private theorem band61LowPart370_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart370 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart362 : Tree := .split .a band61LowPart363 band61LowPart370
private theorem band61LowPart362_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart362 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart363_ok,band61LowPart370_ok⟩

private def band61LowPart374 : Tree := centroidTree%
  "134342237 134342237 a 134342237 134342237 a r 134342287 134342287 a 134342287 134342287 a r s 134342237 134342237 a 134342237 134342237 a r 134342287 134342287 a 134342287 134342287 a r s r 134342337"
  "134342389 s 134342337 134342389 s r s 134342287 134342389 s a 134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s a"
private theorem band61LowPart374_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart374 ⟨⟨7/16,231/512⟩,⟨3/8,7/16⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart375 : Tree := centroidTree%
  "134342491 134342491 a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s 134342491 134342491 a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s a"
private theorem band61LowPart375_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart375 ⟨⟨7/16,231/512⟩,⟨3/8,7/16⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart373 : Tree := .split .s band61LowPart374 band61LowPart375
private theorem band61LowPart373_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart373 ⟨⟨7/16,231/512⟩,⟨3/8,7/16⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart374_ok,band61LowPart375_ok⟩

private def band61LowPart376 : Tree := centroidTree%
  "134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s 134342491 134342591 s s 134342287 134342389 s 134342591 s a"
private theorem band61LowPart376_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart376 ⟨⟨231/512,119/256⟩,⟨3/8,7/16⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart372 : Tree := .split .a band61LowPart373 band61LowPart376
private theorem band61LowPart372_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart372 ⟨⟨7/16,119/256⟩,⟨3/8,7/16⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart373_ok,band61LowPart376_ok⟩

private def band61LowPart377 : Tree := centroidTree%
  "134342389 134342389 a 134342591 s 134342389 134342389 a 134342591 s a"
private theorem band61LowPart377_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart377 ⟨⟨7/16,119/256⟩,⟨7/16,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart371 : Tree := .split .r band61LowPart372 band61LowPart377
private theorem band61LowPart371_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart371 ⟨⟨7/16,119/256⟩,⟨3/8,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart372_ok,band61LowPart377_ok⟩

private def band61LowPart361 : Tree := .split .r band61LowPart362 band61LowPart371
private theorem band61LowPart361_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart361 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart362_ok,band61LowPart371_ok⟩

private def band61LowPart317 : Tree := .split .s band61LowPart318 band61LowPart361
private theorem band61LowPart317_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart317 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart318_ok,band61LowPart361_ok⟩

private def band61LowPart381 : Tree := centroidTree%
  "134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s r 134342083"
  "134342185 s 134342083 134342185 s r s 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 r 134341981 134341981 a 134341981 r"
  "s r 134342083 134342185 s 134342083 134342185 s r s r"
private theorem band61LowPart381_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart381 ⟨⟨119/256,483/1024⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart382 : Tree := centroidTree%
  "134341879 134341981 s 134341879 134341981 s r 134342185 s 134341879 134341981 s 134341879 134341981 s r 134342185 s r"
private theorem band61LowPart382_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart382 ⟨⟨483/1024,245/512⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart380 : Tree := .split .a band61LowPart381 band61LowPart382
private theorem band61LowPart380_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart380 ⟨⟨119/256,245/512⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart381_ok,band61LowPart382_ok⟩

private def band61LowPart383 : Tree := centroidTree%
  "134341981 134341981 a 134341981 134341981 a r 134342185 134342087 a 134342185 134342087 a r s 134341981 134341981 a 134341981 134341981 a r 134342185 134342087 a 134342185 134342087 a r s r"
private theorem band61LowPart383_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart383 ⟨⟨245/512,63/128⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart379 : Tree := .split .a band61LowPart380 band61LowPart383
private theorem band61LowPart379_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart379 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart380_ok,band61LowPart383_ok⟩

private def band61LowPart384 : Tree := centroidTree%
  "134342389 134342343 a 134342389 134342343 a r 134342457 134342315 a 134342457 134342315 a r s 134342389 134342343 a 134342389 134342343 a r 134342457 134342315 a 134342501 r s r 134342201 134342057 a"
  "134342201 134342057 a r 134342171 134342027 a 134342171 134342027 a r s 134342201 134342057 a 134342201 134342057 a r 134342171 134342027 a 134342217 r s r a"
private theorem band61LowPart384_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart384 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart378 : Tree := .split .s band61LowPart379 band61LowPart384
private theorem band61LowPart378_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart378 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart379_ok,band61LowPart384_ok⟩

private def band61LowPart316 : Tree := .split .a band61LowPart317 band61LowPart378
private theorem band61LowPart316_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart316 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart317_ok,band61LowPart378_ok⟩

private def band61LowPart256 : Tree := .split .s band61LowPart257 band61LowPart316
private theorem band61LowPart256_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart256 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart257_ok,band61LowPart316_ok⟩

private def band61LowPart248 : Tree := .split .r band61LowPart249 band61LowPart256
private theorem band61LowPart248_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart248 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart249_ok,band61LowPart256_ok⟩

private def band61LowPart387 : Tree := centroidTree%
  "1"
private theorem band61LowPart387_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart387 ⟨⟨63/128,35/64⟩,⟨0,1/4⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart390 : Tree := centroidTree%
  "134341055 134341159 s 134341055 134341159 s r 134341365 s 134341055 134341159 s 134341055 134341159 s r 134341365 s r 134341777 s 134341159 134341365 s 134341159 134341365 s r 134341777 s a"
private theorem band61LowPart390_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart390 ⟨⟨63/128,259/512⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart391 : Tree := centroidTree%
  "134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s 134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s r 134341571"
  "134341571 a 134341571 134341571 a r 134341721 134341577 a 134341721 134341577 a r s 134341571 134341571 a 134341571 134341571 a r 134341721 134341577 a 134341721 134341577 a r s r s"
private theorem band61LowPart391_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart391 ⟨⟨259/512,133/256⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart389 : Tree := .split .a band61LowPart390 band61LowPart391
private theorem band61LowPart389_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart389 ⟨⟨63/128,133/256⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart390_ok,band61LowPart391_ok⟩

private def band61LowPart392 : Tree := centroidTree%
  "134341159 134341159 a 134341159 134341159 a r 134341365 134341355 a 134341365 134341355 a r s 134341159 134341159 a 134341159 134341159 a r 134341365 134341355 a 134341365 134341355 a r s r 134341515"
  "s 134341159 134341261 s 134341159 134341261 s r 134341225 s a"
private theorem band61LowPart392_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart392 ⟨⟨133/256,35/64⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart388 : Tree := .split .a band61LowPart389 band61LowPart392
private theorem band61LowPart388_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart388 ⟨⟨63/128,35/64⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart389_ok,band61LowPart392_ok⟩

private def band61LowPart386 : Tree := .split .r band61LowPart387 band61LowPart388
private theorem band61LowPart386_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart386 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart387_ok,band61LowPart388_ok⟩

private def band61LowPart393 : Tree := centroidTree%
  "1 134341975 134341833 a 134341975 134341833 a r 134341945 134341801 a 134341945 134341801 a r s 134341975 134341833 a 134341975 134341833 a r 134341945 134341801 a 134341945 134341801 a r s r"
  "134341961 134341929 s 134341961 134341929 s r s r 1 134341737 134341703 s 134341737 134341703 s r 134341671 s r a 1 134341447 134341157 a 134341447 134341157 a r 134341381 134341087 a"
  "134341381 134341087 a r s r a"
private theorem band61LowPart393_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart393 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart385 : Tree := .split .s band61LowPart386 band61LowPart393
private theorem band61LowPart385_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart385 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart386_ok,band61LowPart393_ok⟩

private def band61LowPart247 : Tree := .split .a band61LowPart248 band61LowPart385
private theorem band61LowPart247_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart247 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart248_ok,band61LowPart385_ok⟩

private def band61LowPart227 : Tree := .split .s band61LowPart228 band61LowPart247
private theorem band61LowPart227_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart227 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart228_ok,band61LowPart247_ok⟩

private def band61LowPart398 : Tree := centroidTree%
  "1"
private theorem band61LowPart398_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart398 ⟨⟨35/64,77/128⟩,⟨0,1/4⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart400 : Tree := centroidTree%
  "121967 134340117 s 121755 134339695 s 121755 134339695 s r 134340117 s a 121755 134339483 a 121755 134339483 a r 134339695 134339695 a 134339695 134339695 a r s 121755 134339483 a 121755"
  "134339483 a r 134339695 134339695 a 134339695 134339695 a r s r 134339907 134339907 a 134339907 134339907 a r 134340117 134340117 a 134340117 134340117 a r s 134339907 134339907 a 134339907 134339907"
  "a r 134340117 134340117 a 134340117 134340117 a r s r s a"
private theorem band61LowPart400_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart400 ⟨⟨35/64,147/256⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart401 : Tree := centroidTree%
  "134339483 134339483 a 134339483 134339483 a r 134339695 134339695 a 134339695 134339695 a r s 134339483 134339483 a 134339483 134339483 a r 134339695 134339695 a 134339695 134339695 a r s r 134339907"
  "134340117 s 134339907 134340117 s r s 134339483 134339695 s 134339483 134339695 s r 134340117 s a"
private theorem band61LowPart401_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart401 ⟨⟨147/256,77/128⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart399 : Tree := .split .a band61LowPart400 band61LowPart401
private theorem band61LowPart399_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart399 ⟨⟨35/64,77/128⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart400_ok,band61LowPart401_ok⟩

private def band61LowPart397 : Tree := .split .r band61LowPart398 band61LowPart399
private theorem band61LowPart397_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart397 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart398_ok,band61LowPart399_ok⟩

private def band61LowPart402 : Tree := centroidTree%
  "1 134340327 134340327 a 134340327 134340327 a r 134340535 s 134340327 134340327 a 134340327 134340327 a r 134340535 s r 134340951 s r 1 134340535 134340791 s r a 1 134340535 134340291"
  "a 134340535 134340291 a r 134340501 134340209 a 134340501 134340209 a r s r a"
private theorem band61LowPart402_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart402 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart396 : Tree := .split .s band61LowPart397 band61LowPart402
private theorem band61LowPart396_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart396 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart397_ok,band61LowPart402_ok⟩

private def band61LowPart403 : Tree := centroidTree%
  "1 134341007 134340717 a 134341007 134340717 a r 134340935 134340641 a 134340935 134340641 a r s r 1 134340863 134340567 a 134340863 134340567 a r 134340791 134340493 a 134340791 134340493 a r"
  "s r s 1 134340425 134340129 a 134340425 134340129 a r 134340347 134340049 a 134340347 134340049 a r s r 1 134340375 134340299 s r s a"
private theorem band61LowPart403_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart403 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart395 : Tree := .split .s band61LowPart396 band61LowPart403
private theorem band61LowPart395_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart395 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart396_ok,band61LowPart403_ok⟩

private def band61LowPart405 : Tree := centroidTree%
  "1 134339695 134339695 a 134339695 134339695 a r r 1 134340081 134339791 a 134340081 134339791 a r r s 1 134339587 134339297 a 134339587 134339297 a r 134339499 134339205 a 134339499 134339205"
  "a r s r a 1 134339999 134339705 a 134339999 134339705 a r 134339915 134339619 a 134339915 134339619 a r s r 1 134339411 134339113 a 134339411 134339113 a r 134339433 s"
  "r a s"
private theorem band61LowPart405_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart405 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart406 : Tree := centroidTree%
  "1 134339833 134339533 a 134339833 134339533 a r 134339859 s r 134339777 s 134339347 134339171 s a"
private theorem band61LowPart406_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart406 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart404 : Tree := .split .s band61LowPart405 band61LowPart406
private theorem band61LowPart404_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart404 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart405_ok,band61LowPart406_ok⟩

private def band61LowPart394 : Tree := .split .a band61LowPart395 band61LowPart404
private theorem band61LowPart394_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart394 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart395_ok,band61LowPart404_ok⟩

private def band61LowPart226 : Tree := .split .a band61LowPart227 band61LowPart394
private theorem band61LowPart226_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart226 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart227_ok,band61LowPart394_ok⟩

private def band61LowPart216 : Tree := .split .s band61LowPart217 band61LowPart226
private theorem band61LowPart216_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart216 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart217_ok,band61LowPart226_ok⟩

private def band61LowPart411 : Tree := centroidTree%
  "118945 1 119823 119385 119605 134337551 s 119605 134337551 s r s a 119385 134337113 a 119385 134337113 a r 134337551 134337551 a 134337551 134337551 a r s a r s"
private theorem band61LowPart411_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart411 ⟨⟨21/32,91/128⟩,⟨0,1/2⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart412 : Tree := centroidTree%
  "1 134337985 134337985 a 134337985 134337985 a r r 1 134338417 134338417 a 134338417 134338417 a r r s 1 134337985 134337985 a 134337985 134337985 a r 134338417 134338417 a 134338417 134338417"
  "a r s r a 1 134338845 134338845 a 134338845 134338845 a r 134339097 134338805 a 134339097 134338805 a r s r 1 134338613 134338321 a 134338613 134338321 a r 134338513 134338217"
  "a 134338513 134338217 a r s r a s"
private theorem band61LowPart412_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart412 ⟨⟨21/32,91/128⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart410 : Tree := .split .s band61LowPart411 band61LowPart412
private theorem band61LowPart410_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart410 ⟨⟨21/32,91/128⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart411_ok,band61LowPart412_ok⟩

private def band61LowPart414 : Tree := centroidTree%
  "1 118503 118945 134336673 a 118945 134336673 a r s 118503 134336231 a 118503 134336231 a r 134336673 134336673 a 134336673 134336673 a r s a r 1 134337113 134337113 a 134337113"
  "134337113 a r r 1 134337551 134337551 a 134337551 134337551 a r r s 1 134337113 134337113 a 134337113 134337113 a r 134337551 134337481 a 134337551 134337481 a r s r a"
  "s"
private theorem band61LowPart414_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart414 ⟨⟨91/128,49/64⟩,⟨0,1/2⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart415 : Tree := centroidTree%
  "1 134337985 134337949 a 134337985 134337949 a r 134338133 134337841 a 134338133 134337841 a r s r 1 134338145 134338041 s r s 1 134337779 134337669 s r 134337559 s a"
private theorem band61LowPart415_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart415 ⟨⟨91/128,49/64⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart413 : Tree := .split .s band61LowPart414 band61LowPart415
private theorem band61LowPart413_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart413 ⟨⟨91/128,49/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart414_ok,band61LowPart415_ok⟩

private def band61LowPart409 : Tree := .split .a band61LowPart410 band61LowPart413
private theorem band61LowPart409_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart409 ⟨⟨21/32,49/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart410_ok,band61LowPart413_ok⟩

private def band61LowPart417 : Tree := centroidTree%
  "1 134336231 134336231 a 134336231 134336231 a r 134336673 134336673 a 134336673 134336673 a r s r 1 134336231 134336231 a 134336231 134336231 a r 134336673 134336567 a 134336673 134336567 a r"
  "s r a 1 134337113 134337021 a 134337113 134337021 a r 134337315 s r 1 134336855 134336733 s r a s 1 134337197 134336611 a r 1 134336965 134336369 a r s"
  "s"
private theorem band61LowPart417_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart417 ⟨⟨49/64,105/128⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart418 : Tree := centroidTree%
  "1 134336231 134336405 s r 134336277 s 134335961 134335693 s a 1 134336021 134335427 a r 1 134335765 134335159 a r s s"
private theorem band61LowPart418_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart418 ⟨⟨105/128,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart416 : Tree := .split .a band61LowPart417 band61LowPart418
private theorem band61LowPart416_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart416 ⟨⟨49/64,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart417_ok,band61LowPart418_ok⟩

private def band61LowPart408 : Tree := .split .a band61LowPart409 band61LowPart416
private theorem band61LowPart408_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart408 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart409_ok,band61LowPart416_ok⟩

private def band61LowPart419 : Tree := centroidTree%
  "1 134339003 134338709 a 134339003 134338709 a r 134339023 s r 134338931 s 134338529 134338333 s a 1 134338743 134338135 a r 1 134338557 134337937 a r s s 1 134337937 134337339"
  "a r 1 134337727 134337117 a r s 1 134337519 134336897 a r 134337559 s s a 1 134336733 134336125 a r 1 134336501 134335881 a r s 134336529 134336301 s s"
  "1 134335511 134334891 a r 134335523 s 134335273 s a a"
private theorem band61LowPart419_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart419 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart407 : Tree := .split .s band61LowPart408 band61LowPart419
private theorem band61LowPart407_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart407 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart408_ok,band61LowPart419_ok⟩

private def band61LowPart215 : Tree := .split .a band61LowPart216 band61LowPart407
private theorem band61LowPart215_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart215 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart216_ok,band61LowPart407_ok⟩

private def band61LowPart427 : Tree := centroidTree%
  "1"
private theorem band61LowPart427_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart427 ⟨⟨7/16,63/128⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart432 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s r 134342895"
  "134342875 a 134342895 134342875 a r 134342953 s 134342895 134342875 a 134342895 134342875 a r 134342953 s r s 134342693 134342693 a 134342693 134342693 a r 134342795 s 134342693 134342693 a 134342693"
  "134342693 a r 134342795 s r 134342825 s a"
private theorem band61LowPart432_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart432 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart433 : Tree := centroidTree%
  "134342711 134342571 a 134342711 134342571 a r 134342685 134342543 a 134342685 134342543 a r s"
private theorem band61LowPart433_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart433 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart431 : Tree := .split .a band61LowPart432 band61LowPart433
private theorem band61LowPart431_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart431 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart432_ok,band61LowPart433_ok⟩

private def band61LowPart434 : Tree := centroidTree%
  "134342941 134342799 a 134342941 134342799 a r 134342915 134342773 a 134342915 134342773 a r s 134342657 134342515 a 134342657 134342515 a r 134342631 134342487 a 134342631 134342487 a r s a"
private theorem band61LowPart434_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart434 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart430 : Tree := .split .s band61LowPart431 band61LowPart434
private theorem band61LowPart430_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart430 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart431_ok,band61LowPart434_ok⟩

private def band61LowPart435 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 134342795 r 134342895 134342875 a 134342895 134342875 a r 134342953 s 134342967 r s 134342693 134342693 a"
  "134342693 134342693 a r 134342795 s 134342795 r 134342825 s a 134342711 134342571 a 134342755 r 134342685 134342543 a 134342727 r s a 134342941 134342799 a 134342983 r 134342915 134342773 a 134342957"
  "r s 134342657 134342515 a 134342701 r 134342631 134342487 a 134342673 r s a s"
private theorem band61LowPart435_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart435 ⟨⟨7/16,119/256⟩,⟨3/8,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart429 : Tree := .split .r band61LowPart430 band61LowPart435
private theorem band61LowPart429_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart429 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart430_ok,band61LowPart435_ok⟩

private def band61LowPart436 : Tree := centroidTree%
  "134342427 134342285 a 134342427 134342285 a r 134342399 134342255 a 134342399 134342255 a r s 134342427 134342285 a 134342473 r 134342399 134342255 a 134342445 r s r 134342417 134342387 s 134342417 134342387"
  "s r s 134342187 134342157 s 134342187 134342157 s r 134342127 s a"
private theorem band61LowPart436_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart436 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart428 : Tree := .split .a band61LowPart429 band61LowPart436
private theorem band61LowPart428_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart428 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart429_ok,band61LowPart436_ok⟩

private def band61LowPart426 : Tree := .split .r band61LowPart427 band61LowPart428
private theorem band61LowPart426_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart426 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart427_ok,band61LowPart428_ok⟩

private def band61LowPart437 : Tree := centroidTree%
  "1 134342889 134342747 a 134342889 134342747 a r 134342863 134342719 a 134342863 134342719 a r s 134342889 134342747 a 134342931 r 134342863 134342719 a 134342905 r s r 134342837 134342693 a 134342837"
  "134342693 a r 134342853 s 134342837 134342693 a 134342879 r 134342853 s r s r 1 134342647 134342619 s 134342647 134342619 s r 134342593 s r a 1 134342359 134342069 a 134342359"
  "134342069 a r 134342303 134342009 a 134342303 134342009 a r s r a"
private theorem band61LowPart437_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart437 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart425 : Tree := .split .s band61LowPart426 band61LowPart437
private theorem band61LowPart425_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart425 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart426_ok,band61LowPart437_ok⟩

private def band61LowPart438 : Tree := centroidTree%
  "1 134342829 134342539 a 134342829 134342539 a r 134342777 134342485 a 134342777 134342485 a r s r 1 134342725 134342431 a 134342811 r 134342673 134342377 a 134342761 r s r s 1"
  "134342247 134341951 a 134342247 134341951 a r 134342189 134341891 a 134342189 134341891 a r s r 134342225 s a"
private theorem band61LowPart438_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart438 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart424 : Tree := .split .s band61LowPart425 band61LowPart438
private theorem band61LowPart424_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart424 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart425_ok,band61LowPart438_ok⟩

private def band61LowPart439 : Tree := centroidTree%
  "1 134341899 134341607 a 134341899 134341607 a r 134341837 134341543 a 134341837 134341543 a r s r 1 134341775 134341479 a 134341775 134341479 a r 134341713 134341415 a 134341713 134341415 a r"
  "s r s 1 134341313 134341017 a 134341313 134341017 a r 134341247 134340947 a 134341247 134340947 a r s r 134341279 s a 1 134341749 134341147 a r 1 134341627 134341015 a"
  "r s s"
private theorem band61LowPart439_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart439 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart423 : Tree := .split .a band61LowPart424 band61LowPart439
private theorem band61LowPart423_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart423 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart424_ok,band61LowPart439_ok⟩

private def band61LowPart440 : Tree := centroidTree%
  "1 134340821 134340751 s r 134340679 s 134340537 s 134340221 134339915 s a 1 134339613 134338997 a r 1 134339449 134338821 a r s 134339509 134339349 s s a"
private theorem band61LowPart440_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart440 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart422 : Tree := .split .a band61LowPart423 band61LowPart440
private theorem band61LowPart422_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart422 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart423_ok,band61LowPart440_ok⟩

private def band61LowPart441 : Tree := centroidTree%
  "134342709 134342609 s 134342507 s 134342113 134341891 s a 1 134341505 134340883 a r 1 134341383 134340751 a r s 134341459 134341339 s s a 134340463 134340325 s 134340185 s 134339189 a"
  "a"
private theorem band61LowPart441_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart441 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart421 : Tree := .split .s band61LowPart422 band61LowPart441
private theorem band61LowPart421_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart421 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart422_ok,band61LowPart441_ok⟩

private def band61LowPart442 : Tree := centroidTree%
  "1 134338371 134337739 a r 134338425 s 134338243 s 134337353 134336945 s a 134336075 134334773 a 134335619 134334271 a s a 134337879 134336535 a 134337515 134336127 a s 134335165 1 a 0"
  "s a s"
private theorem band61LowPart442_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart442 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart420 : Tree := .split .a band61LowPart421 band61LowPart442
private theorem band61LowPart420_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart420 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart421_ok,band61LowPart442_ok⟩

private def band61LowPart214 : Tree := .split .s band61LowPart215 band61LowPart420
private theorem band61LowPart214_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart214 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart215_ok,band61LowPart420_ok⟩

private def band61LowPart447 : Tree := centroidTree%
  "121543 119823 120689 121543 121117 121331 121543 134339271 a 134339271 r s 134339059 134339059 a 134339059 r 134339271 134339271 a 134339271 r s a s a s 120689 120257 120473 134338201 a"
  "134338201 r 134338417 s s 120041 134337985 s 134338417 s a a 120903 134338845 134338845 a s 134339059 134339271 s s 134338631 134338845 s 134339271 s a 134338845 134338845 a 134339271 134339271"
  "a s a 134339271 r s a 119983 r s a"
private theorem band61LowPart447_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart447 ⟨⟨7/16,21/32⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart448 : Tree := centroidTree%
  "122389 134340951 s 122389 121967 134340117 s a 134340951 s a 134339695 134339695 a 134339695 134339695 a a 134339695 134339695 a 134339695 a a 134339695 r 134340117 134340117 a s 134340951 134340311"
  "a s a 117617 r 134342591 134341653 a s"
private theorem band61LowPart448_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart448 ⟨⟨7/16,21/32⟩,⟨1/2,3/4⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart446 : Tree := .split .s band61LowPart447 band61LowPart448
private theorem band61LowPart446_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart446 ⟨⟨7/16,21/32⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart447_ok,band61LowPart448_ok⟩

private def band61LowPart449 : Tree := centroidTree%
  "109567"
private theorem band61LowPart449_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart449 ⟨⟨7/16,21/32⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart445 : Tree := .split .r band61LowPart446 band61LowPart449
private theorem band61LowPart445_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart445 ⟨⟨7/16,21/32⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart446_ok,band61LowPart449_ok⟩

private def band61LowPart454 : Tree := centroidTree%
  "118945 119823 119385 119605 134337551 s s a 119385 134337113 a 134337551 134337551 a s a 134337551 r s 118503 118945 134336673 a 134336673 r s 118503 134336231 a 134336231 r 134336673"
  "134336673 a 134336673 r s a 134337113 134337113 a 134337113 r 134337551 134337551 a 134337551 r s 134337113 134337113 a 134337113 r 134337551 134337481 a 134337551 r s a s a"
private theorem band61LowPart454_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart454 ⟨⟨21/32,49/64⟩,⟨1/2,3/4⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart455 : Tree := centroidTree%
  "134337985 134337985 a 134338417 134338417 a s 134337985 134337985 a 134338417 134338417 a s a 134338845 134338845 a 134339097 134338805 a s 134338613 134338321 a 134338513 134338217 a s a s 134337985"
  "134337949 a 134338133 134337841 a s 134338145 134338041 s s 134337779 134337669 s 134337559 s a a 134337711 r"
private theorem band61LowPart455_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart455 ⟨⟨21/32,49/64⟩,⟨1/2,3/4⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart453 : Tree := .split .s band61LowPart454 band61LowPart455
private theorem band61LowPart453_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart453 ⟨⟨21/32,49/64⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart454_ok,band61LowPart455_ok⟩

private def band61LowPart456 : Tree := centroidTree%
  "134336231 134336231 a 134336673 134336673 a s 134336231 134336231 a 134336673 134336567 a s a 134337113 134337021 a 134337315 s 134336855 134336733 s a s 134337551 r 134336231 134336405 s 134336277 s"
  "134335961 134335693 s a a 134337197 134336611 a 134336965 134336369 a s 134336021 134335427 a 134335765 134335159 a s a s"
private theorem band61LowPart456_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart456 ⟨⟨49/64,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart452 : Tree := .split .a band61LowPart453 band61LowPart456
private theorem band61LowPart452_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart452 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart453_ok,band61LowPart456_ok⟩

private def band61LowPart457 : Tree := centroidTree%
  "134339117 134338529 a 134339153 s 134338971 s 134338171 134337763 s a 134336983 134335775 a 134337017 s a"
private theorem band61LowPart457_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart457 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart451 : Tree := .split .s band61LowPart452 band61LowPart457
private theorem band61LowPart451_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart451 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart452_ok,band61LowPart457_ok⟩

private def band61LowPart458 : Tree := centroidTree%
  "109567"
private theorem band61LowPart458_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart458 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart450 : Tree := .split .r band61LowPart451 band61LowPart458
private theorem band61LowPart450_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart450 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart451_ok,band61LowPart458_ok⟩

private def band61LowPart444 : Tree := .split .a band61LowPart445 band61LowPart450
private theorem band61LowPart444_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart444 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart445_ok,band61LowPart450_ok⟩

private def band61LowPart459 : Tree := centroidTree%
  "134340731 134339823 a"
private theorem band61LowPart459_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart459 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart443 : Tree := .split .s band61LowPart444 band61LowPart459
private theorem band61LowPart443_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart443 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart444_ok,band61LowPart459_ok⟩

private def band61LowPart213 : Tree := .split .r band61LowPart214 band61LowPart443
private theorem band61LowPart213_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart213 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart214_ok,band61LowPart443_ok⟩

private def band61LowPart21 : Tree := .split .a band61LowPart22 band61LowPart213
private theorem band61LowPart21_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart21 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart22_ok,band61LowPart213_ok⟩

private def band61LowPart3 : Tree := .split .s band61LowPart4 band61LowPart21
private theorem band61LowPart3_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart4_ok,band61LowPart21_ok⟩

private def band61LowPart463 : Tree := centroidTree%
  "67219349"
private theorem band61LowPart463_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart463 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart467 : Tree := centroidTree%
  "114381 112461 67223245 67222293 1 67222771 134332109 s r 1 67222771 134332109 s r a s a s a"
private theorem band61LowPart467_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart467 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart470 : Tree := centroidTree%
  "115319 67225109 1 67224647 134333973 134333973 a 134333973 134333973 a r s r a s 1 134334431 134334431 a 134334431 134334431 a r 134334885 1 a 134334885 134334885 a r s r"
  "1 134335337 134335527 s r s 1 134334431 134334885 s r 134335099 s a s"
private theorem band61LowPart470_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart470 ⟨⟨7/8,119/128⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart471 : Tree := centroidTree%
  "67224183 1 67223715 1 67224183 134333047 a r s r a 1 134333511 1 a 134333511 134333511 a r 134333973 s r 1 134333511 134333973 s r a s 1 134334833 134334271"
  "a r 1 134334529 134333955 a r s s"
private theorem band61LowPart471_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart471 ⟨⟨119/128,63/64⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart469 : Tree := .split .a band61LowPart470 band61LowPart471
private theorem band61LowPart469_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart469 ⟨⟨7/8,63/64⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart470_ok,band61LowPart471_ok⟩

private def band61LowPart472 : Tree := centroidTree%
  "1 67223715 134333047 s 134332579 134333047 s a 134333973 134333481 a s 134333707 134333141 a 134333379 134332799 a s s r 1 134333047 134332729 a r 1 134332923 134332363 a r s"
  "1 134332571 134331999 a r 0 134332217 134331633 a r s s a"
private theorem band61LowPart472_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart472 ⟨⟨63/64,35/32⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart468 : Tree := .split .a band61LowPart469 band61LowPart472
private theorem band61LowPart468_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart468 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart469_ok,band61LowPart472_ok⟩

private def band61LowPart466 : Tree := .split .s band61LowPart467 band61LowPart468
private theorem band61LowPart466_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart466 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart467_ok,band61LowPart468_ok⟩

private def band61LowPart474 : Tree := centroidTree%
  "67221325 1 1 a s 67221325 67222293 134331157 a 134332109 134332017 a s 134331157 134331157 a 134331477 134330933 a s a s r 1 67220345 134330189 134330189 a s 134330817 134330283 a"
  "134330387 134329841 a s s r 67220345 0 134330189 134329675 a r s 0 134329747 134329209 a r 0 134329293 134328743 a r s s a a"
private theorem band61LowPart474_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart474 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart475 : Tree := centroidTree%
  "1 134332179 134331627 a r 0 134331801 134331237 a r s 0 134331423 134330847 a r 134331341 s s 0 134331073 134330517 a r 0 134330671 134330101 a r s 134330565 134330169"
  "s s a 0 134329959 134329401 a r 134329831 s 1 a 1 1 a s a"
private theorem band61LowPart475_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart475 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart473 : Tree := .split .s band61LowPart474 band61LowPart475
private theorem band61LowPart473_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart473 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart474_ok,band61LowPart475_ok⟩

private def band61LowPart465 : Tree := .split .a band61LowPart466 band61LowPart473
private theorem band61LowPart465_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart465 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart466_ok,band61LowPart473_ok⟩

private def band61LowPart478 : Tree := centroidTree%
  "114381 112461 67223245 67222293 67222771 134332109 s 82663 r 67222771 134332109 s 83445 r a s a s a"
private theorem band61LowPart478_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart478 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart480 : Tree := centroidTree%
  "115319 67225109 67224647 134333973 134333973 a 134333973 r s a s 67224183 67223715 67224183 134333047 a 134333047 r s a 134333511 134333511 a 134333511 r 134333973 s 134333511 134333973 s a s"
  "a 134334431 134334431 a 134334431 r 134334885 134334885 a 134334885 r s 134335337 134335527 s s 134334431 134334885 s 134335099 s a 134334833 134334271 a 134334529 134333955 a s a s 98543"
  "r"
private theorem band61LowPart480_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart480 ⟨⟨7/8,63/64⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart481 : Tree := centroidTree%
  "67223715 134333047 s 134332579 134333047 s a 134333973 134333481 a s 134333047 134332729 a 134332923 134332363 a s a 134333707 134333141 a 134333379 134332799 a s 134332571 134331999 a 134332217 134331633 a"
  "s a s 102179 r"
private theorem band61LowPart481_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart481 ⟨⟨63/64,35/32⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart479 : Tree := .split .a band61LowPart480 band61LowPart481
private theorem band61LowPart479_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart479 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart480_ok,band61LowPart481_ok⟩

private def band61LowPart477 : Tree := .split .s band61LowPart478 band61LowPart479
private theorem band61LowPart477_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart477 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart478_ok,band61LowPart479_ok⟩

private def band61LowPart483 : Tree := centroidTree%
  "67221325 67222293 134331157 a 79507 r 134332109 134332017 a 84989 r s 134331157 134331157 a 81023 r 134331477 134330933 a 86603 r s a s 67220345 134330189 134330189 a 76441 r 134330189"
  "134329675 a 77909 r a s 134330817 134330283 a 82561 r 134330387 134329841 a 88259 r s 134329747 134329209 a 84147 r 134329293 134328743 a 89953 r s a s a"
private theorem band61LowPart483_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart483 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart484 : Tree := centroidTree%
  "134332179 134331627 a 134331801 134331237 a s 134331073 134330517 a 134330671 134330101 a s a 134331423 134330847 a 134331341 s 134330565 134330169 s a s 134329959 134329401 a 134329831 s 134329139 134328693"
  "s a 134329409 134328987 s 134328245 a s a 134327887 r"
private theorem band61LowPart484_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart484 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart482 : Tree := .split .s band61LowPart483 band61LowPart484
private theorem band61LowPart482_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart482 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart483_ok,band61LowPart484_ok⟩

private def band61LowPart476 : Tree := .split .a band61LowPart477 band61LowPart482
private theorem band61LowPart476_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart476 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart477_ok,band61LowPart482_ok⟩

private def band61LowPart464 : Tree := .split .r band61LowPart465 band61LowPart476
private theorem band61LowPart464_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart464 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart465_ok,band61LowPart476_ok⟩

private def band61LowPart462 : Tree := .split .s band61LowPart463 band61LowPart464
private theorem band61LowPart462_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart462 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart463_ok,band61LowPart464_ok⟩

private def band61LowPart488 : Tree := centroidTree%
  "67215195"
private theorem band61LowPart488_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart488 ⟨⟨21/16,49/32⟩,⟨0,1⟩,⟨1/2,9/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart490 : Tree := centroidTree%
  "67217307 67219349 67218335 67219349 67218845 0 67219329 67219073 a 67219329 67219073 a r r 67219329 67219073 a 134328213 r 66081 r r s a s a s"
private theorem band61LowPart490_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart490 ⟨⟨21/16,91/64⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart492 : Tree := centroidTree%
  "67217307"
private theorem band61LowPart492_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart492 ⟨⟨91/64,49/32⟩,⟨0,1⟩,⟨9/16,19/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart494 : Tree := centroidTree%
  "67218335 67218845 0 67218815 67218559 a 67218815 67218559 a r r s 0 67218575 67218321 a 67218575 67218321 a r 67218451 s r a s 67218335 0 67217823 67217991 s r a"
  "0 67218215 67217937 s r 67217707 a s a"
private theorem band61LowPart494_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart494 ⟨⟨91/64,49/32⟩,⟨0,1/2⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart495 : Tree := centroidTree%
  "67218335 67218845 67218815 67218559 a 67218815 67218559 a r 66713 r s 67218575 67218321 a 67218575 67218321 a r 67218451 s 67371 r a s 67218335 67217823 67217991 s 59467 r a"
  "67218215 67217937 s 68021 r 67217707 a s a"
private theorem band61LowPart495_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart495 ⟨⟨91/64,49/32⟩,⟨1/2,1⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart493 : Tree := .split .r band61LowPart494 band61LowPart495
private theorem band61LowPart493_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart493 ⟨⟨91/64,49/32⟩,⟨0,1⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart494_ok,band61LowPart495_ok⟩

private def band61LowPart491 : Tree := .split .s band61LowPart492 band61LowPart493
private theorem band61LowPart491_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart491 ⟨⟨91/64,49/32⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart492_ok,band61LowPart493_ok⟩

private def band61LowPart489 : Tree := .split .a band61LowPart490 band61LowPart491
private theorem band61LowPart489_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart489 ⟨⟨21/16,49/32⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart490_ok,band61LowPart491_ok⟩

private def band61LowPart487 : Tree := .split .s band61LowPart488 band61LowPart489
private theorem band61LowPart487_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart487 ⟨⟨21/16,49/32⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart488_ok,band61LowPart489_ok⟩

private def band61LowPart497 : Tree := centroidTree%
  "67215195"
private theorem band61LowPart497_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart497 ⟨⟨49/32,7/4⟩,⟨0,1⟩,⟨1/2,9/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart499 : Tree := centroidTree%
  "67217307 67216261 0 67216785 67217089 s r 0 67216785 67216595 s r a s a 0 67217779 67217489 s r 67217283 a 0 67217197 67216685 a r s 0 67216783 67216285 a"
  "r 0 67216175 67215661 a r s a s 67216261 0 67216421 67215933 a r s 0 67216105 67215629 a r 0 67215443 67214955 a r s a 0 67215785 67215283 a"
  "r 67215457 s 67215087 67214433 s a s a"
private theorem band61LowPart499_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart499 ⟨⟨49/32,7/4⟩,⟨0,1/2⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart500 : Tree := centroidTree%
  "67217307 67216261 67216785 67217089 s 49961 r 67216785 67216595 s 50461 r a s a 67217779 67217489 s 60029 r 67217283 a 67217197 67216685 a 69997 r s 67216783 67216285 a 61785"
  "r 67216175 67215661 a 71333 r s a s 67216261 67216421 67215933 a 51409 r s 67216105 67215629 a 0 r 67215443 67214955 a 0 r s a 67215785 67215283 a 62961"
  "r 67215457 s 67215087 67214433 s a s a"
private theorem band61LowPart500_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart500 ⟨⟨49/32,7/4⟩,⟨1/2,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart498 : Tree := .split .r band61LowPart499 band61LowPart500
private theorem band61LowPart498_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart498 ⟨⟨49/32,7/4⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart499_ok,band61LowPart500_ok⟩

private def band61LowPart496 : Tree := .split .s band61LowPart497 band61LowPart498
private theorem band61LowPart496_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart496 ⟨⟨49/32,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart497_ok,band61LowPart498_ok⟩

private def band61LowPart486 : Tree := .split .a band61LowPart487 band61LowPart496
private theorem band61LowPart486_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart486 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart487_ok,band61LowPart496_ok⟩

private def band61LowPart506 : Tree := centroidTree%
  "134329209 134329149 s 0 67219849 67219857 s r 0 67219599 67219721 s 67219599 67219721 s r 67219595 s r a 0 67219609 67219343 a 67219609 67219343 a r 67219361 67219093 a 67219361"
  "67219093 a r s r s a 134328669 0 67219265 67219019 s r 67218773 s a s"
private theorem band61LowPart506_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart506 ⟨⟨21/16,175/128⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart507 : Tree := centroidTree%
  "0 67219587 67219327 a 67219587 67219327 a r r 0 67219333 67219071 a 67219333 67219071 a r r s 0 67219069 67218809 a 67219069 67218809 a r 67218957 s r a 0"
  "67219079 67218813 a 67219079 67218813 a r 67218977 s r 67218699 a s 0 67218723 67218181 a r 0 67218219 67217663 a r s s"
private theorem band61LowPart507_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart507 ⟨⟨175/128,91/64⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart505 : Tree := .split .a band61LowPart506 band61LowPart507
private theorem band61LowPart505_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart505 ⟨⟨21/16,91/64⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart506_ok,band61LowPart507_ok⟩

private def band61LowPart508 : Tree := centroidTree%
  "0 67218699 67218433 s r 67218167 s 67218179 67217635 s a 0 67217657 67217137 a r 0 67217101 67216567 a r s a 0 67217637 67217091 a r 67217421 s 67216859 67216309"
  "s a s"
private theorem band61LowPart508_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart508 ⟨⟨91/64,49/32⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart504 : Tree := .split .a band61LowPart505 band61LowPart508
private theorem band61LowPart504_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart504 ⟨⟨21/16,49/32⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart505_ok,band61LowPart508_ok⟩

private def band61LowPart509 : Tree := centroidTree%
  "0 1 67218281 a r 0 1 67217789 a r s 67218029 67217531 s a 67218211 67217033 a s 67216897 67215759 a 67215849 0 a s a"
private theorem band61LowPart509_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart509 ⟨⟨21/16,49/32⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart503 : Tree := .split .s band61LowPart504 band61LowPart509
private theorem band61LowPart503_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart503 ⟨⟨21/16,49/32⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart504_ok,band61LowPart509_ok⟩

private def band61LowPart510 : Tree := centroidTree%
  "0 67216613 67216089 a r 67216343 s 67215877 67215275 s a 67215769 67214673 a s 67214829 67213779 a 67213575 0 a s a 67214617 0 a 0 s 0 a s"
private theorem band61LowPart510_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart510 ⟨⟨49/32,7/4⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart502 : Tree := .split .a band61LowPart503 band61LowPart510
private theorem band61LowPart502_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart502 ⟨⟨21/16,7/4⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart503_ok,band61LowPart510_ok⟩

private def band61LowPart516 : Tree := centroidTree%
  "134329209 134329149 s 67219849 67219857 s 72151 r 67219599 67219721 s 134328709 r 67219595 s 72499 r a 67219609 67219343 a 67219609 67219343 a r 67219361 67219093 a 67219361 67219093 a r"
  "s 79401 r s a"
private theorem band61LowPart516_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart516 ⟨⟨21/16,175/128⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart517 : Tree := centroidTree%
  "67219587 67219327 a 67219587 67219327 a r 69425 r 67219333 67219071 a 67219333 67219071 a r 73189 r s 67219069 67218809 a 67219069 67218809 a r 67218957 s 73903 r a 67219079"
  "67218813 a 67219079 67218813 a r 67218977 s 80165 r 67218699 a s"
private theorem band61LowPart517_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart517 ⟨⟨175/128,91/64⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart515 : Tree := .split .a band61LowPart516 band61LowPart517
private theorem band61LowPart515_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart515 ⟨⟨21/16,91/64⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart516_ok,band61LowPart517_ok⟩

private def band61LowPart518 : Tree := centroidTree%
  "134328669 67219265 67219019 s 85775 r 67218773 s a 67218723 67218181 a 87423 r 67218219 67217663 a 93453 r s a"
private theorem band61LowPart518_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart518 ⟨⟨21/16,91/64⟩,⟨1/2,1⟩,⟨21/32,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart514 : Tree := .split .s band61LowPart515 band61LowPart518
private theorem band61LowPart514_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart514 ⟨⟨21/16,91/64⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart515_ok,band61LowPart518_ok⟩

private def band61LowPart519 : Tree := centroidTree%
  "67218699 67218433 s 74609 r 67218167 s 67218179 67217635 s a 67217657 67217137 a 76769 r 67217101 67216567 a 84097 r s a 67217637 67217091 a 89109 r 67217421 s 67216859 67216309"
  "s a s"
private theorem band61LowPart519_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart519 ⟨⟨91/64,49/32⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart513 : Tree := .split .a band61LowPart514 band61LowPart519
private theorem band61LowPart513_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart513 ⟨⟨21/16,49/32⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart514_ok,band61LowPart519_ok⟩

private def band61LowPart520 : Tree := centroidTree%
  "67218847 67218281 a 67218367 67217789 a s 67218029 67217531 s a 67218211 67217033 a s 67216897 67215759 a 67215849 67214661 a s a 134329699 r"
private theorem band61LowPart520_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart520 ⟨⟨21/16,49/32⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart512 : Tree := .split .s band61LowPart513 band61LowPart520
private theorem band61LowPart512_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart512 ⟨⟨21/16,49/32⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart513_ok,band61LowPart520_ok⟩

private def band61LowPart521 : Tree := centroidTree%
  "67216613 67216089 a 78231 r 67216343 s 67215877 67215275 s a 67215769 67214673 a s 67214829 67213779 a 67213575 67212471 a s a 67214617 67213469 a 67214143 s 67212991 67211765 s a"
  "s"
private theorem band61LowPart521_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart521 ⟨⟨49/32,7/4⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart511 : Tree := .split .a band61LowPart512 band61LowPart521
private theorem band61LowPart511_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart511 ⟨⟨21/16,7/4⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart512_ok,band61LowPart521_ok⟩

private def band61LowPart501 : Tree := .split .r band61LowPart502 band61LowPart511
private theorem band61LowPart501_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart501 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart502_ok,band61LowPart511_ok⟩

private def band61LowPart485 : Tree := .split .s band61LowPart486 band61LowPart501
private theorem band61LowPart485_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart485 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart486_ok,band61LowPart501_ok⟩

private def band61LowPart461 : Tree := .split .a band61LowPart462 band61LowPart485
private theorem band61LowPart461_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart461 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart462_ok,band61LowPart485_ok⟩

private def band61LowPart526 : Tree := centroidTree%
  "1 1 a 1 0 a s 0 s 0 0 a 0 s 0 s a 134335387 134334807 a 134335107 134334517 a s 134334827 134334225 a 134334821 s s 134334225 134333639"
  "a 134333921 134333323 a s 134333897 134333599 s s a 134333051 134332459 a 134333009 s 134332687 134332363 s s 134332155 134331809 s 134331461 s a a 134334547 134334273 s 134333997 s 134333301"
  "134332705 s a 134332041 1 a 1 1 a s a s r"
private theorem band61LowPart526_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart526 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart527 : Tree := centroidTree%
  "134330969 1 s 1 s 1 a 1 1 a 1 0 a s s 1 1 a 1 1 a s 0 0 a 0 s s a"
private theorem band61LowPart527_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart527 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart525 : Tree := .split .a band61LowPart526 band61LowPart527
private theorem band61LowPart525_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart525 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart526_ok,band61LowPart527_ok⟩

private def band61LowPart528 : Tree := centroidTree%
  "67217267 107173 a 0 0 a s 0 a 0 s 0 a"
private theorem band61LowPart528_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart528 ⟨⟨21/16,7/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart524 : Tree := .split .a band61LowPart525 band61LowPart528
private theorem band61LowPart524_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart524 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart525_ok,band61LowPart528_ok⟩

private def band61LowPart531 : Tree := centroidTree%
  "134335387 134334807 a 134335107 134334517 a s 134334225 134333639 a 134333921 134333323 a s a 134334827 134334225 a 134334821 s 134333897 134333599 s a s 134336127 r 134333051 134332459 a 134333009 s"
  "134332155 134331809 s a 134332687 134332363 s 134331461 a s 134333861 r a 134335071 134332617 a s 134330969 134330597 s 134330225 s 134329773 134328979 s a 134328567 67218489 a 67218859 108731 a"
  "s a 134332583 r 134331231 s a"
private theorem band61LowPart531_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart531 ⟨⟨7/8,21/16⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart532 : Tree := centroidTree%
  "67217267 107173 a 107457 106177 a s 105939 104697 a 67214461 s a 67213021 101677 a a 134326225 134321059 a s"
private theorem band61LowPart532_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart532 ⟨⟨21/16,7/4⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart530 : Tree := .split .a band61LowPart531 band61LowPart532
private theorem band61LowPart530_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart530 ⟨⟨7/8,7/4⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart531_ok,band61LowPart532_ok⟩

private def band61LowPart533 : Tree := centroidTree%
  "134327295"
private theorem band61LowPart533_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart533 ⟨⟨7/8,7/4⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart529 : Tree := .split .r band61LowPart530 band61LowPart533
private theorem band61LowPart529_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart529 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart530_ok,band61LowPart533_ok⟩

private def band61LowPart523 : Tree := .split .r band61LowPart524 band61LowPart529
private theorem band61LowPart523_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart523 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart524_ok,band61LowPart529_ok⟩

private def band61LowPart534 : Tree := centroidTree%
  "134333449 1 a 134334015 r 1 1 a 134333487 r s 1 0 a 134331371 r 0 134330749 r s a 0 134332959 r 0 134332431 r s 112399 111775 s a"
  "s 0 134328665 r 110217 s 108177 a 109499 106543 a s a 105377 102539 a 103541 100501 a s 101197 0 s a a"
private theorem band61LowPart534_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart534 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart522 : Tree := .split .s band61LowPart523 band61LowPart534
private theorem band61LowPart522_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart522 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart523_ok,band61LowPart534_ok⟩

private def band61LowPart460 : Tree := .split .s band61LowPart461 band61LowPart522
private theorem band61LowPart460_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart460 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart461_ok,band61LowPart522_ok⟩

private def band61LowPart2 : Tree := .split .a band61LowPart3 band61LowPart460
private theorem band61LowPart2_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart3_ok,band61LowPart460_ok⟩

private def band61LowPart0 : Tree := .split .s band61LowPart1 band61LowPart2
private theorem band61LowPart0_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart1_ok,band61LowPart2_ok⟩

private def band61LowPart537 : Tree := centroidTree%
  "67188041"
private theorem band61LowPart537_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart537 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart540 : Tree := centroidTree%
  "67210737"
private theorem band61LowPart540_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart540 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart542 : Tree := centroidTree%
  "67200619"
private theorem band61LowPart542_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart542 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart544 : Tree := centroidTree%
  "67205909 67210737 67208375 67209569 0 67210291 67209873 a r 0 67209453 0 a r a s 67209569 67210291 67209873 a 0 r 67209453 67209033 a 0 r a s r s a"
  "s"
private theorem band61LowPart544_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart544 ⟨⟨35/16,77/32⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart545 : Tree := centroidTree%
  "67205909 67208375 0 67209569 67209217 a r 67208903 s 0 0 0 a r 0 s a s 0 67208375 67207155 0 0 a s a 0 0 a 0 s 0"
  "a s r a 67208375 67209569 67209217 a 67208811 67208403 a a 67208903 67208065 a s s 67208375 67207155 67208273 67207879 a s a 67207997 67207589 a 67207225 s 67207467 67206385 s"
  "a s a 0 r r s"
private theorem band61LowPart545_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart545 ⟨⟨77/32,21/8⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart543 : Tree := .split .a band61LowPart544 band61LowPart545
private theorem band61LowPart543_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart543 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart544_ok,band61LowPart545_ok⟩

private def band61LowPart541 : Tree := .split .s band61LowPart542 band61LowPart543
private theorem band61LowPart541_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart541 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart542_ok,band61LowPart543_ok⟩

private def band61LowPart539 : Tree := .split .a band61LowPart540 band61LowPart541
private theorem band61LowPart539_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart539 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart540_ok,band61LowPart541_ok⟩

private def band61LowPart548 : Tree := centroidTree%
  "67200619"
private theorem band61LowPart548_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart548 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart550 : Tree := centroidTree%
  "67205909 67207155 0 s 67207155 0 s a 0 0 a s 0 0 a 0 s a 67207155 67207485 67207089 a 67206695 67206299 a a s 67206653 67205545 s 67205839 a"
  "s 67206535 67206491 s 67206695 a 67206313 67205931 a a 67206187 67205397 a s 67205023 67204207 a s a 0 r r s"
private theorem band61LowPart550_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart550 ⟨⟨21/8,91/32⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart551 : Tree := centroidTree%
  "67203329 67205909 67204635 0 s a 0 0 a a s 0 0 a s 67203329 67204635 67205909 67205275 67205413 s 67205275 67205037 s a a 67205275 67204661 s 67204933 67204283 s"
  "a 67204563 67204193 a a a 0 r s s 67205549 67205167 a 67204785 67204401 a a 67204607 67203817 a s 67203389 67202571 a s 67204299 67203025 s 67203533 67202233 s a"
  "67201753 67200933 a s a s 0 r r"
private theorem band61LowPart551_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart551 ⟨⟨91/32,49/16⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart549 : Tree := .split .a band61LowPart550 band61LowPart551
private theorem band61LowPart549_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart549 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart550_ok,band61LowPart551_ok⟩

private def band61LowPart547 : Tree := .split .s band61LowPart548 band61LowPart549
private theorem band61LowPart547_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart547 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart548_ok,band61LowPart549_ok⟩

private def band61LowPart552 : Tree := centroidTree%
  "67200619 67203329 0 0 a s 67203329 0 a 0 s a 0 0 a s 0 0 a 0 s 0 s 0 a a 67203329 0 a 67204635 67203985 0"
  "s a 0 s 0 0 a 0 s a 0 0 a a 0 r s 67202769 0 s 67202003 0 s a 0 s 0 0 a 0 s a"
  "s 0 0 0 a s a 0 r 0 r r s"
private theorem band61LowPart552_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart552 ⟨⟨49/16,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart546 : Tree := .split .a band61LowPart547 band61LowPart552
private theorem band61LowPart546_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart546 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart547_ok,band61LowPart552_ok⟩

private def band61LowPart538 : Tree := .split .a band61LowPart539 band61LowPart546
private theorem band61LowPart538_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart538 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart539_ok,band61LowPart546_ok⟩

private def band61LowPart536 : Tree := .split .s band61LowPart537 band61LowPart538
private theorem band61LowPart536_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart536 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart537_ok,band61LowPart538_ok⟩

private def band61LowPart559 : Tree := centroidTree%
  "67213009 67215195 67214111 0 67214913 67214447 a r s a s 67213009 67214111 0 67213983 67213515 a r s 0 67213817 67213363 a r 67213347 s a s a 0 67215153 67214675"
  "a r 67214767 s 0 67214199 67213719 a r 67213789 s a 67214087 67213083 a s 67213543 67212809 s 67212587 a 67212077 0 a s a s"
private theorem band61LowPart559_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart559 ⟨⟨7/4,63/32⟩,⟨0,1/2⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart560 : Tree := centroidTree%
  "67213009 67211883 0 67212819 67212377 a r s a 0 67212909 67212453 a r 67212415 s 67212295 67211481 s a s 67211883 0 67211935 67211491 a r s 0 67211883 67211493 a"
  "r 67211341 s a 67211385 67210545 s 67210475 a s a 67211629 67210669 a 0 0 a s 0 0 a 0 s a s"
private theorem band61LowPart560_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart560 ⟨⟨63/32,35/16⟩,⟨0,1/2⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart558 : Tree := .split .a band61LowPart559 band61LowPart560
private theorem band61LowPart558_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart558 ⟨⟨7/4,35/16⟩,⟨0,1/2⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart559_ok,band61LowPart560_ok⟩

private def band61LowPart562 : Tree := centroidTree%
  "67213009 67215195 67214111 67214913 67214447 a 0 r s a 67214111 67213983 67213515 a 0 r s 67213817 67213363 a 0 r 67213347 s a a s 67215153 67214675 a 0 r"
  "67214767 s 67214199 67213719 a 0 r 67213789 s a 67214087 67213083 a s 67213543 67212809 s 67212587 a 67212077 67211067 a s a s"
private theorem band61LowPart562_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart562 ⟨⟨7/4,63/32⟩,⟨1/2,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart563 : Tree := centroidTree%
  "67213009 67211883 67212819 67212377 a 0 r s a 67212909 67212453 a 0 r 67212415 s 67212295 67211481 s a s 67211883 67211935 67211491 a 0 r s 67211883 67211493 a 0"
  "r 67211341 s a 67211385 67210545 s 67210475 a s a 67211629 67210669 a 67210055 67209043 a s 67209705 67208741 a 67208675 s a s"
private theorem band61LowPart563_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart563 ⟨⟨63/32,35/16⟩,⟨1/2,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart561 : Tree := .split .a band61LowPart562 band61LowPart563
private theorem band61LowPart561_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart561 ⟨⟨7/4,35/16⟩,⟨1/2,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart562_ok,band61LowPart563_ok⟩

private def band61LowPart557 : Tree := .split .r band61LowPart558 band61LowPart561
private theorem band61LowPart557_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart557 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart558_ok,band61LowPart561_ok⟩

private def band61LowPart564 : Tree := centroidTree%
  "67212725 0 a 0 s 0 a 0 s 0 0 a 0 s a 67212725 67211669 a 67212027 s 67211259 67209825 s a 67210699 67208391 a s 67209151 67207031 a 67206071"
  "67203739 a s a r"
private theorem band61LowPart564_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart564 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart556 : Tree := .split .s band61LowPart557 band61LowPart564
private theorem band61LowPart556_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart556 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart557_ok,band61LowPart564_ok⟩

private def band61LowPart566 : Tree := centroidTree%
  "0 67211061 67210631 a r 67210457 s 67210489 67209569 s a 0 0 a s 67209629 0 s 0 s 0 a a 0 0 a s 0 0 a 0 s"
  "0 s 0 a a 0 0 a s"
private theorem band61LowPart566_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart566 ⟨⟨35/16,21/8⟩,⟨0,1/2⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart567 : Tree := centroidTree%
  "67211061 67210631 a 0 r 67210457 s 67210489 67209569 s a 67209563 67208649 a s 67209629 67208681 s 67208765 a 67207733 67206817 a s a 67208405 67206653 s 67206481 67204623 s a"
  "s 67207901 67207037 a 67206171 67205303 a a 67206517 67204687 a s 67204551 67202613 a s a 67204901 67202763 a 67202847 s 67200619 67198467 a 67198199 s a s"
private theorem band61LowPart567_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart567 ⟨⟨35/16,21/8⟩,⟨1/2,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart565 : Tree := .split .r band61LowPart566 band61LowPart567
private theorem band61LowPart565_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart565 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart566_ok,band61LowPart567_ok⟩

private def band61LowPart555 : Tree := .split .a band61LowPart556 band61LowPart565
private theorem band61LowPart555_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart555 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart556_ok,band61LowPart565_ok⟩

private def band61LowPart568 : Tree := centroidTree%
  "0 0 a 99177 96659 a 67206913 s 67204495 92679 s a 134316131 s 90611 85541 a 0 s a r"
private theorem band61LowPart568_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart568 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart554 : Tree := .split .s band61LowPart555 band61LowPart568
private theorem band61LowPart554_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart554 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart555_ok,band61LowPart568_ok⟩

private def band61LowPart569 : Tree := centroidTree%
  "0 0 a 0 s 0 s 0 a 0 0 a 0 s a 67204435 67203565 a 67202853 s 67203305 67201015 s a 67200671 67198725 a s 67201571 67199173 s 67199833"
  "a 67196773 67194819 a s a 67197735 67193515 s 67193451 a s 67198091 67196347 a 67194601 67192851 a a 67194221 67190327 a s 67189141 0 a s a r 0 0 a"
  "s"
private theorem band61LowPart569_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart569 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band61LowPart553 : Tree := .split .a band61LowPart554 band61LowPart569
private theorem band61LowPart553_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart553 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart554_ok,band61LowPart569_ok⟩

private def band61LowPart535 : Tree := .split .s band61LowPart536 band61LowPart553
private theorem band61LowPart535_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowPart535 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart536_ok,band61LowPart553_ok⟩

def band61LowTree : Tree := .split .a band61LowPart0 band61LowPart535
private theorem band61LowTree_ok : accepts sharedFloor WideLog.register (1/16) band61Low band61LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band61LowPart0_ok,band61LowPart535_ok⟩

theorem band61Low_checked : check sharedFloor WideLog.register (1/16) band61Low band61LowTree band61Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band61LowTree_ok⟩

def band61Atlas : Atlas := .split 4 band61High band61HighTree (.low band61Low band61LowTree)

theorem band61_valid : band61Atlas.ValidWith (check sharedFloor WideLog.register) band61Range 1 := by
  exact ⟨by decide +kernel,by decide +kernel,band61High_checked,by decide +kernel,band61Low_checked⟩

end Borcea.FiniteExclusions.CriticalCover
