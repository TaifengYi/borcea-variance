import Borcea.CentroidCriticalTable

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def band64Range : Range := ⟨64,67,48,7/2,21002/10000⟩

def band64High : Band := ⟨63,66,10689/10000,41588/10000⟩

private def band64HighPart1 : Tree := centroidTree%
  "101873"
private theorem band64HighPart1_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart4 : Tree := centroidTree%
  "0 110485 118057 114381 118057 116245 0 117157 118057 117609 134335785 134335785 a s a s 117157 116703 134334885 s a 134335337 134335785 s 0 a s a 134335785 r r 114985"
  "r s a s a s a"
private theorem band64HighPart4_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart8 : Tree := centroidTree%
  "0 2 2 2 2 6 2 6 a 2 134342185 134342591 s a r s a s a s a"
private theorem band64HighPart8_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart8 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart10 : Tree := centroidTree%
  "2"
private theorem band64HighPart10_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart10 ⟨⟨0,7/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart12 : Tree := centroidTree%
  "2 2 2 2 0 2 6 a r s s s 6 a 6 6 a 6 6 a s 6 0 a 6 0 a s s a 6 134343397"
  "134344105 s 134342995 134343397 s 134343567 s a a 2 134344553 a 134345003 134344481 a s 134344023 134343475 a 134343941 134343383 a s a s 122131 r r a"
private theorem band64HighPart12_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart12 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart15 : Tree := centroidTree%
  "2 2 2 0 2 6 a r 0 6 6 a r s s a a 2 2 2 0 2 782201 a r s s a 2 0 2 6"
  "a r s 0 912989 6 a r 0 913029 0 a r s s 0 6 6 a r 0 6 0 a r s 0 6 0 a r 0"
  "s s a a s"
private theorem band64HighPart15_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart15 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart16 : Tree := centroidTree%
  "0 6 6 a r 0 6 6 a r s 0 6 6 a r 0 6 0 a r s s 6 a 0 a 1 0 a s"
private theorem band64HighPart16_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart16 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart14 : Tree := .split .a band64HighPart15 band64HighPart16
private theorem band64HighPart14_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart14 ⟨⟨7/32,7/16⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart15_ok,band64HighPart16_ok⟩

private def band64HighPart18 : Tree := centroidTree%
  "2 2 134344725 s s 2 2 134344873 a s 134344791 134344725 134344691 0 r s s 134344791 134344757 s 134344725 135917415 134344691 a s 121597 r s a s a"
private theorem band64HighPart18_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart18 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart19 : Tree := centroidTree%
  "134344937 134344407 a 134344873 134344333 a s 134343857 134343775 s 134343291 134343199 134343153 s s a a 134344791 134344261 134344223 s a 134344679 134344399 a 134344625 134344277 a s 134344115 134343825 a"
  "0 s a s 134342391 r 134343615 134343321 a 134343573 134343277 a s 134343107 a 134343611 134343213 134342879 a s 134343015 a s a s 134339549 r"
private theorem band64HighPart19_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart19 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart17 : Tree := .split .a band64HighPart18 band64HighPart19
private theorem band64HighPart17_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart17 ⟨⟨7/32,7/16⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart18_ok,band64HighPart19_ok⟩

private def band64HighPart13 : Tree := .split .r band64HighPart14 band64HighPart17
private theorem band64HighPart13_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart13 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart14_ok,band64HighPart17_ok⟩

private def band64HighPart11 : Tree := .split .s band64HighPart12 band64HighPart13
private theorem band64HighPart11_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart12_ok,band64HighPart13_ok⟩

private def band64HighPart9 : Tree := .split .a band64HighPart10 band64HighPart11
private theorem band64HighPart9_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart9 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart10_ok,band64HighPart11_ok⟩

private def band64HighPart7 : Tree := .split .s band64HighPart8 band64HighPart9
private theorem band64HighPart7_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart7 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart8_ok,band64HighPart9_ok⟩

private def band64HighPart20 : Tree := centroidTree%
  "114819 0 114179 0 134331575 a s a s"
private theorem band64HighPart20_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart20 ⟨⟨0,7/16⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart6 : Tree := .split .r band64HighPart7 band64HighPart20
private theorem band64HighPart6_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart7_ok,band64HighPart20_ok⟩

private def band64HighPart24 : Tree := centroidTree%
  "121543 119823 1 0 a 120689 121543 121543 121117 121331 134339271 s s a a s 120689 121117 134338845 a 134339271 0 a s s 120257 120689 0 a s 0 0"
  "a 0 s s a 134339271 r a 134339271 r r 114655 r s a"
private theorem band64HighPart24_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart24 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart27 : Tree := centroidTree%
  "123223 122389 0 a 122389 121967 122389 122179 134340117 s 134340117 r a s a r 1 122807 134340951 134340951 a s 122599 134340535 s 134340951 s 134340535 134340951 s a a"
  "134340951 r 122353 r r s a 114491 r"
private theorem band64HighPart27_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart27 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart28 : Tree := centroidTree%
  "6 6 a 6 0 a s 0 a 123637 124049 134341777 a s 134341365 134341365 a 134341777 134341777 a s a 134342185 134342185 a 134342591 134342591 a s 134342185 134342185 a"
  "134342529 134342247 a s a s 134342591 r 134341365 134341365 a 134341777 134341777 a s 134341365 134341295 a 134341515 134341225 a s a 134342023 134341737 a 134341961 134341671 a s 134341543 134341477"
  "s a s 134342407 r a 122285 r r 114345 r"
private theorem band64HighPart28_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart28 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart26 : Tree := .split .s band64HighPart27 band64HighPart28
private theorem band64HighPart26_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart26 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart27_ok,band64HighPart28_ok⟩

private def band64HighPart29 : Tree := centroidTree%
  "0 0 a 121967 0 a 0 0 a s 0 a 134340117 r 134340535 134340535 a 134340951 134340791 a s 134340535 0 a 0 0 a s a s 134340951 r"
  "134339695 134339695 a 134340081 134339791 a s 134340105 s 134339695 134339609 s 134339521 s a a 134340151 r r 114491 r 0 134341007 134340717 a 134340013 r 134341035 s 134340965 s 134340529"
  "134340375 s a 134339941 134339347 a 134339777 134339171 a s a r 114345 r s"
private theorem band64HighPart29_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart29 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart25 : Tree := .split .a band64HighPart26 band64HighPart29
private theorem band64HighPart25_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart25 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart26_ok,band64HighPart29_ok⟩

private def band64HighPart23 : Tree := .split .s band64HighPart24 band64HighPart25
private theorem band64HighPart23_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart23 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart24_ok,band64HighPart25_ok⟩

private def band64HighPart32 : Tree := centroidTree%
  "0 118945 119823 0 a s 134337551 r 118945 134337113 134337113 a 134337551 134337551 a s s 118503 134336673 134336673 a s 134337113 134337551 s s a a 134337985 134337985 a 134338417"
  "134338417 a s 134338845 134338845 a 134339209 s s 134337985 134337985 a 134338417 s 134338727 s a 134338355 134337779 a 134338145 134337559 a s a s 134339271 r r 114819 r"
private theorem band64HighPart32_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart32 ⟨⟨21/32,49/64⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart33 : Tree := centroidTree%
  "0 134336231 134336231 a 134336673 s 134336673 a 134337431 0 a s 134337439 0 s s 134337893 r 134336533 134335961 a 134336527 s 134336275 s a r 114819 r"
private theorem band64HighPart33_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart33 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart31 : Tree := .split .a band64HighPart32 band64HighPart33
private theorem band64HighPart31_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart31 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart32_ok,band64HighPart33_ok⟩

private def band64HighPart34 : Tree := centroidTree%
  "0 134339117 134338529 a 134338931 134338333 a s 134338171 a 134338971 134337763 a s 134336983 134335775 a 134337017 s a r 114491 r"
private theorem band64HighPart34_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart34 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart30 : Tree := .split .s band64HighPart31 band64HighPart34
private theorem band64HighPart30_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart30 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart31_ok,band64HighPart34_ok⟩

private def band64HighPart22 : Tree := .split .a band64HighPart23 band64HighPart30
private theorem band64HighPart22_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart22 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart23_ok,band64HighPart30_ok⟩

private def band64HighPart37 : Tree := centroidTree%
  "1 0 a 134342995 134342755 a 134342983 134342701 a s 134343015 s 134342473 134342187 a 134342505 s 134342449 s a 134341991 134341411 a 134341869 134341279 a s a 122131 r r 114179"
  "r 0 134342913 134342337 a 134342811 134342225 a s 134341749 134341147 a 134341627 134341015 a s a r 114013 r s 0 134340821 134340221 a 134340679 134340069 a s 134340537 134339915 a"
  "134340393 134339761 a s s 134339831 134339671 s 134339509 s a r 114179 r a"
private theorem band64HighPart37_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart37 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart38 : Tree := centroidTree%
  "134338607 134338425 s 134338243 s 134337353 134336945 s a 134336075 134334773 a 0 0 a s a 114179 r"
private theorem band64HighPart38_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart38 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart36 : Tree := .split .a band64HighPart37 band64HighPart38
private theorem band64HighPart36_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart36 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart37_ok,band64HighPart38_ok⟩

private def band64HighPart40 : Tree := centroidTree%
  "0 134342709 134342659 s 134342609 s 134342113 a 134341505 134340883 a 134341383 134340751 a s a 134340463 134340325 s 134339189 a a r 113847 r 134337879 0 a 113847 r 0 134331575"
  "r a a"
private theorem band64HighPart40_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart40 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart42 : Tree := centroidTree%
  "0 134342507 134342405 134342355 s s 134341891 134341779 s a 134341261 134340619 a 134341139 134340487 a s a 134340185 134340047 s 134338869 a a r 0 0 a a"
private theorem band64HighPart42_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart42 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart43 : Tree := centroidTree%
  "134331409 134331409 a 86917 0 0 63755 0 s a 63755 63623 0 s 63623 63559 0 s 63559 0 s a s a s 63755 63623 63559 63525 0 r s"
  "63559 63525 0 r s a s 63623 63559 63525 0 r s 63559 63525 0 r s a s a s a a a r r"
private theorem band64HighPart43_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart43 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart41 : Tree := .split .r band64HighPart42 band64HighPart43
private theorem band64HighPart41_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart41 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart42_ok,band64HighPart43_ok⟩

private def band64HighPart39 : Tree := .split .s band64HighPart40 band64HighPart41
private theorem band64HighPart39_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart39 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart40_ok,band64HighPart41_ok⟩

private def band64HighPart35 : Tree := .split .s band64HighPart36 band64HighPart39
private theorem band64HighPart35_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart35 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart36_ok,band64HighPart39_ok⟩

private def band64HighPart21 : Tree := .split .s band64HighPart22 band64HighPart35
private theorem band64HighPart21_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart21 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart22_ok,band64HighPart35_ok⟩

private def band64HighPart5 : Tree := .split .a band64HighPart6 band64HighPart21
private theorem band64HighPart5_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart6_ok,band64HighPart21_ok⟩

private def band64HighPart3 : Tree := .split .s band64HighPart4 band64HighPart5
private theorem band64HighPart3_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart4_ok,band64HighPart5_ok⟩

private def band64HighPart47 : Tree := centroidTree%
  "67219349"
private theorem band64HighPart47_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart47 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart49 : Tree := centroidTree%
  "114381 112461 67223245 67222293 0 67223245 134332109 a r s a 134332109 r s a 0 67225109 0 0 a 0 s s 67224183 0 0 a s 0 s a 134335785"
  "r r 67224013 r 0 67223715 134333047 s 134333047 a 134333973 134333481 a s 134333975 s 134333047 134332729 a 134333197 s 134332849 s a r 134332877 r a s"
private theorem band64HighPart49_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart49 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart50 : Tree := centroidTree%
  "0 67221325 0 0 a s 0 s 134334419 r 67221325 67220345 134330189 134329675 a s a 134330817 134330283 a 134330387 67220977 a s 134329747 0 a 0 0 a s a"
  "s 134330253 0 s 0 a 0 0 a s s a r 134333185 r"
private theorem band64HighPart50_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart50 ⟨⟨35/32,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart48 : Tree := .split .a band64HighPart49 band64HighPart50
private theorem band64HighPart48_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart48 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart49_ok,band64HighPart50_ok⟩

private def band64HighPart46 : Tree := .split .s band64HighPart47 band64HighPart48
private theorem band64HighPart46_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart46 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart47_ok,band64HighPart48_ok⟩

private def band64HighPart52 : Tree := centroidTree%
  "67215195 67219349 67217307 0 67218335 0 0 a s 67218335 0 s a r 134328213 r s a 67217307 0 0 a s 0 0 a 0 s a 134328213 r a"
  "s"
private theorem band64HighPart52_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart52 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart53 : Tree := centroidTree%
  "0 67220345 67219849 67220003 s a 67220285 0 a s 67219733 0 a 0 s a 0 0 a 0 s 0 a s r 0 0 a 0 s a 0"
  "0 a s 134331435 r 0 134326371 r 0 134325249 r s 67215265 67214143 s s 0 134324305 r 67214215 s 67212991 s a a"
private theorem band64HighPart53_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart53 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart51 : Tree := .split .s band64HighPart52 band64HighPart53
private theorem band64HighPart51_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart51 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart52_ok,band64HighPart53_ok⟩

private def band64HighPart45 : Tree := .split .a band64HighPart46 band64HighPart51
private theorem band64HighPart45_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart45 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart46_ok,band64HighPart51_ok⟩

private def band64HighPart55 : Tree := centroidTree%
  "0 0 0 a 0 s 0 a 0 s 134336997 r r 134332547 r 0 0 a 134331541 r 0 134330823 r s 0 134329177 r 0 134328359 r s a"
  "0 134330103 r 0 134329383 r s 0 134327541 r 108995 s a s a 0 134326775 r 67216993 s 67215479 a 107211 104577 a s 104157 101677 a 101913 99227 a"
  "s a a"
private theorem band64HighPart55_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart55 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart57 : Tree := centroidTree%
  "0 0 a 0 s 0 a 0 a"
private theorem band64HighPart57_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart57 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart59 : Tree := centroidTree%
  "134331907"
private theorem band64HighPart59_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart59 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart61 : Tree := centroidTree%
  "134331575"
private theorem band64HighPart61_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart61 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart64 : Tree := centroidTree%
  "134331409"
private theorem band64HighPart64_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart64 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart66 : Tree := centroidTree%
  "134331337"
private theorem band64HighPart66_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart66 ⟨⟨7/8,21/16⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart68 : Tree := centroidTree%
  "134304549"
private theorem band64HighPart68_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart68 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart71 : Tree := centroidTree%
  "134304501"
private theorem band64HighPart71_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart71 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart73 : Tree := centroidTree%
  "63559 63525 4 r s 63559 63525 4 r s a 63559 63525 4 r s 63559 63525 4 r s a a 63559 63525 4 r s 63559 63525 4 r"
  "s a 63559 63525 4 r s 63559 63525 4 r s a a a"
private theorem band64HighPart73_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart73 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart74 : Tree := centroidTree%
  "63559 63525 4 r s 63559 63525 4 r s a 63559 0 4 r s 63559 0 4 r s a a 63559 0 4 r s 63559 0 4 r"
  "s a 63559 0 4 r s 63559 0 s a a a"
private theorem band64HighPart74_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart74 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart72 : Tree := .split .a band64HighPart73 band64HighPart74
private theorem band64HighPart72_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart72 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart73_ok,band64HighPart74_ok⟩

private def band64HighPart70 : Tree := .split .r band64HighPart71 band64HighPart72
private theorem band64HighPart70_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart70 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart71_ok,band64HighPart72_ok⟩

private def band64HighPart75 : Tree := centroidTree%
  "0 63559 0 s 0 a r 0 a 0 a 0 a"
private theorem band64HighPart75_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart75 ⟨⟨35/32,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart69 : Tree := .split .a band64HighPart70 band64HighPart75
private theorem band64HighPart69_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart69 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart70_ok,band64HighPart75_ok⟩

private def band64HighPart67 : Tree := .split .s band64HighPart68 band64HighPart69
private theorem band64HighPart67_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart67 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart68_ok,band64HighPart69_ok⟩

private def band64HighPart65 : Tree := .split .r band64HighPart66 band64HighPart67
private theorem band64HighPart65_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart65 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart66_ok,band64HighPart67_ok⟩

private def band64HighPart63 : Tree := .split .s band64HighPart64 band64HighPart65
private theorem band64HighPart63_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart63 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart64_ok,band64HighPart65_ok⟩

private def band64HighPart76 : Tree := centroidTree%
  "0 0 a"
private theorem band64HighPart76_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart76 ⟨⟨21/16,7/4⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart62 : Tree := .split .a band64HighPart63 band64HighPart76
private theorem band64HighPart62_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart62 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart63_ok,band64HighPart76_ok⟩

private def band64HighPart60 : Tree := .split .s band64HighPart61 band64HighPart62
private theorem band64HighPart60_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart60 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart61_ok,band64HighPart62_ok⟩

private def band64HighPart58 : Tree := .split .s band64HighPart59 band64HighPart60
private theorem band64HighPart58_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart58 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart59_ok,band64HighPart60_ok⟩

private def band64HighPart56 : Tree := .split .r band64HighPart57 band64HighPart58
private theorem band64HighPart56_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart56 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart57_ok,band64HighPart58_ok⟩

private def band64HighPart54 : Tree := .split .s band64HighPart55 band64HighPart56
private theorem band64HighPart54_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart54 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart55_ok,band64HighPart56_ok⟩

private def band64HighPart44 : Tree := .split .s band64HighPart45 band64HighPart54
private theorem band64HighPart44_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart44 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart45_ok,band64HighPart54_ok⟩

private def band64HighPart2 : Tree := .split .a band64HighPart3 band64HighPart44
private theorem band64HighPart2_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart3_ok,band64HighPart44_ok⟩

private def band64HighPart0 : Tree := .split .s band64HighPart1 band64HighPart2
private theorem band64HighPart0_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart1_ok,band64HighPart2_ok⟩

private def band64HighPart79 : Tree := centroidTree%
  "67188041"
private theorem band64HighPart79_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart79 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart81 : Tree := centroidTree%
  "67200619"
private theorem band64HighPart81_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart81 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart83 : Tree := centroidTree%
  "67210737 67205909 67208375 0 0 a 0 0 a a 134319601 r s s a"
private theorem band64HighPart83_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart83 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart85 : Tree := centroidTree%
  "67205909 0 134317239 r 0 134316081 r s 0 134316747 r 0 134314459 r s a s 67205909 67203329 0 0 r s a 0 134315231 r 67203969 s 0 134313709 r"
  "67202339 s a s a"
private theorem band64HighPart85_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart85 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart86 : Tree := centroidTree%
  "67203329 0 0 r s 0 0 r 67200707 s s 67203329 0 0 r s 0 0 r 67199071 s s a 0 0 r 0 0 r s 0 0"
  "r 0 0 r s a 67200267 67197433 s 67198737 67195795 s a s a"
private theorem band64HighPart86_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart86 ⟨⟨49/16,7/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart84 : Tree := .split .a band64HighPart85 band64HighPart86
private theorem band64HighPart84_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart84 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart85_ok,band64HighPart86_ok⟩

private def band64HighPart82 : Tree := .split .a band64HighPart83 band64HighPart84
private theorem band64HighPart82_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart82 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart83_ok,band64HighPart84_ok⟩

private def band64HighPart80 : Tree := .split .s band64HighPart81 band64HighPart82
private theorem band64HighPart80_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart80 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart81_ok,band64HighPart82_ok⟩

private def band64HighPart78 : Tree := .split .s band64HighPart79 band64HighPart80
private theorem band64HighPart78_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart78 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart79_ok,band64HighPart80_ok⟩

private def band64HighPart90 : Tree := centroidTree%
  "67215195 67213009 0 0 a s a 0 0 a s 134328213 r 67213009 0 134322633 r s 0 134321873 r 0 134320831 r s a 0 134321093 r 67210689 s 67210321"
  "67208675 s a s a 67213357 67212027 s 67211259 a 67210699 67208391 a s 67209151 67207031 a 67206071 94875 a s a s"
private theorem band64HighPart90_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart90 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart91 : Tree := centroidTree%
  "0 134320773 r 0 134319021 r s 67208405 s 0 134319063 r 67208339 s 67206481 s a 0 134317347 r 67206517 s 67206761 67204687 s a 67204551 67202613 a s a 67204901"
  "67202763 a 67202847 s 67201995 67198199 s a s"
private theorem band64HighPart91_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart91 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart89 : Tree := .split .a band64HighPart90 band64HighPart91
private theorem band64HighPart89_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart89 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart90_ok,band64HighPart91_ok⟩

private def band64HighPart92 : Tree := centroidTree%
  "67205035 67202853 s 67203305 a 67200671 67198725 a s 67197735 s 67201571 67199833 a 67198099 s 67193451 s a 67198091 67196347 a 67194221 s 67194601 67192851 a 67190327 s a 0 0"
  "a s a"
private theorem band64HighPart92_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart92 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart88 : Tree := .split .a band64HighPart89 band64HighPart92
private theorem band64HighPart88_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart88 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart89_ok,band64HighPart92_ok⟩

private def band64HighPart93 : Tree := centroidTree%
  "0 0 a 134324719 0 0 a 0 a s r 0 0 a a"
private theorem band64HighPart93_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart93 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64HighPart87 : Tree := .split .s band64HighPart88 band64HighPart93
private theorem band64HighPart87_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart87 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart88_ok,band64HighPart93_ok⟩

private def band64HighPart77 : Tree := .split .s band64HighPart78 band64HighPart87
private theorem band64HighPart77_ok : accepts sharedFloor WideLog.register (1) band64High band64HighPart77 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart78_ok,band64HighPart87_ok⟩

def band64HighTree : Tree := .split .a band64HighPart0 band64HighPart77
private theorem band64HighTree_ok : accepts sharedFloor WideLog.register (1) band64High band64HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64HighPart0_ok,band64HighPart77_ok⟩

theorem band64High_checked : check sharedFloor WideLog.register (1) band64High band64HighTree band64Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band64HighTree_ok⟩

def band64Low : Band := ⟨63,66,20685/10000,41588/10000⟩

private def band64LowPart1 : Tree := centroidTree%
  "101873"
private theorem band64LowPart1_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart5 : Tree := centroidTree%
  "2"
private theorem band64LowPart5_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart5 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart7 : Tree := centroidTree%
  "110485"
private theorem band64LowPart7_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart7 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart9 : Tree := centroidTree%
  "118057"
private theorem band64LowPart9_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart9 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart11 : Tree := centroidTree%
  "114381"
private theorem band64LowPart11_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart11 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart13 : Tree := centroidTree%
  "118057"
private theorem band64LowPart13_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart13 ⟨⟨21/32,49/64⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart15 : Tree := centroidTree%
  "116245"
private theorem band64LowPart15_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart15 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨11/16,23/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart17 : Tree := centroidTree%
  "117157 1 118057 117609 134335785 134335785 a 134335785 134335785 a r s a r s 117157 1 116703 134334885 134334885 a 134334885 134334885 a r s r a 1 134335337 134335337 a"
  "134335337 134335337 a r 134335785 s r 1 134335337 134335785 s r a s a"
private theorem band64LowPart17_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart17 ⟨⟨49/64,7/8⟩,⟨0,1/2⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart18 : Tree := centroidTree%
  "117157 118057 117609 134335785 134335785 a 134335785 r s a s 117157 116703 134334885 134334885 a 134334885 r s a 134335337 134335337 a 134335337 r 134335785 s 134335337 134335785 s a s"
  "a 95561 r"
private theorem band64LowPart18_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart18 ⟨⟨49/64,7/8⟩,⟨1/2,1⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart16 : Tree := .split .r band64LowPart17 band64LowPart18
private theorem band64LowPart16_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart16 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart17_ok,band64LowPart18_ok⟩

private def band64LowPart14 : Tree := .split .s band64LowPart15 band64LowPart16
private theorem band64LowPart14_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart14 ⟨⟨49/64,7/8⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart15_ok,band64LowPart16_ok⟩

private def band64LowPart12 : Tree := .split .a band64LowPart13 band64LowPart14
private theorem band64LowPart12_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart12 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart13_ok,band64LowPart14_ok⟩

private def band64LowPart10 : Tree := .split .s band64LowPart11 band64LowPart12
private theorem band64LowPart10_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart10 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart11_ok,band64LowPart12_ok⟩

private def band64LowPart8 : Tree := .split .a band64LowPart9 band64LowPart10
private theorem band64LowPart8_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart8 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart9_ok,band64LowPart10_ok⟩

private def band64LowPart6 : Tree := .split .s band64LowPart7 band64LowPart8
private theorem band64LowPart6_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart6 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart7_ok,band64LowPart8_ok⟩

private def band64LowPart4 : Tree := .split .a band64LowPart5 band64LowPart6
private theorem band64LowPart4_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart5_ok,band64LowPart6_ok⟩

private def band64LowPart22 : Tree := centroidTree%
  "2"
private theorem band64LowPart22_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart22 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart24 : Tree := centroidTree%
  "2"
private theorem band64LowPart24_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart24 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart26 : Tree := centroidTree%
  "2"
private theorem band64LowPart26_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart26 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart28 : Tree := centroidTree%
  "2"
private theorem band64LowPart28_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart28 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart31 : Tree := centroidTree%
  "2"
private theorem band64LowPart31_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart31 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart33 : Tree := centroidTree%
  "6"
private theorem band64LowPart33_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart33 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart35 : Tree := centroidTree%
  "2 6 1 6 124253 6 124355 1 134342185 134342185 a r s a s a 6 6 6 1 6 134342591 a r s a s 1 6 6 134342389 s"
  "s 1 6 134342237 a r 134342287 s 134342389 s a 134342287 134342287 a 134342389 134342389 a s a 134342491 134342491 a 134342591 134342591 a s 134342491 1 a 1 1 a"
  "s a s r a s r r a"
private theorem band64LowPart35_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart35 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart37 : Tree := centroidTree%
  "2"
private theorem band64LowPart37_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart37 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart39 : Tree := centroidTree%
  "6 124253 6 124355 134342185 s 124355 134342185 124407 134342185 s r s r 124355 124407 134342185 s 124407 134342185 s r s 124355 124407 134342185 s 134342185 r s r r"
  "124355 134342185 s 124355 134342185 s r 124355 134342185 s 124355 134342185 s r r a a s a"
private theorem band64LowPart39_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart39 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart41 : Tree := centroidTree%
  "6 6 6 6 134342591 a 6 134342591 a r 6 134342591 a 6 134342591 a r r 6 134342591 a 6 134342591 a r 134342591 r r s a s"
private theorem band64LowPart41_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart41 ⟨⟨105/256,217/512⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart45 : Tree := centroidTree%
  "6 6 134342389 s 6 134342389 s r s 6 6 134342389 s 6 134342389 s r s r 6 134342237 a 6 134342237 a r 134342287 s 6 134342237 a 6"
  "134342237 a r 134342287 s r 134342389 s 6 134342237 a 6 134342237 a r 134342287 s 6 134342237 a 6 134342237 a r 134342287 s r 134342389 s r a"
private theorem band64LowPart45_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart45 ⟨⟨217/512,441/1024⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart46 : Tree := centroidTree%
  "134342287 134342287 a 134342287 134342287 a r 134342287 134342287 a 134342287 134342287 a r r 134342389 134342389 a 134342389 134342389 a r 134342389 134342389 a 134342389 134342389 a r r s"
private theorem band64LowPart46_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart46 ⟨⟨441/1024,7/16⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart44 : Tree := .split .a band64LowPart45 band64LowPart46
private theorem band64LowPart44_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart44 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart45_ok,band64LowPart46_ok⟩

private def band64LowPart47 : Tree := centroidTree%
  "134342491 134342491 a 134342491 134342491 a r 134342491 134342491 a 134342491 134342491 a r r 134342591 134342591 a 134342591 134342591 a r 134342591 134342591 a 134342591 134342591 a r r s 134342491"
  "134342491 a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s 134342491 134342491 a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s r a"
private theorem band64LowPart47_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart47 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart43 : Tree := .split .s band64LowPart44 band64LowPart47
private theorem band64LowPart43_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart43 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart44_ok,band64LowPart47_ok⟩

private def band64LowPart49 : Tree := centroidTree%
  "6 6 134342389 s 6 134342389 s r s 6 134342237 a 6 134342237 a r 134342287 s 6 134342237 a 6 134342237 a r 134342287 s r 134342389 s a 134342287"
  "134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s a 134342491 134342491 a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s 134342491 134342491"
  "a 134342491 134342491 a r 134342591 134342591 a 134342591 134342591 a r s a s"
private theorem band64LowPart49_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart49 ⟨⟨217/512,7/16⟩,⟨3/8,7/16⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart50 : Tree := centroidTree%
  "134342389 134342389 a 134342591 s"
private theorem band64LowPart50_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart50 ⟨⟨217/512,7/16⟩,⟨7/16,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart48 : Tree := .split .r band64LowPart49 band64LowPart50
private theorem band64LowPart48_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart48 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart49_ok,band64LowPart50_ok⟩

private def band64LowPart42 : Tree := .split .r band64LowPart43 band64LowPart48
private theorem band64LowPart42_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart42 ⟨⟨217/512,7/16⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart43_ok,band64LowPart48_ok⟩

private def band64LowPart40 : Tree := .split .a band64LowPart41 band64LowPart42
private theorem band64LowPart40_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart40 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart41_ok,band64LowPart42_ok⟩

private def band64LowPart38 : Tree := .split .s band64LowPart39 band64LowPart40
private theorem band64LowPart38_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart38 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart39_ok,band64LowPart40_ok⟩

private def band64LowPart36 : Tree := .split .a band64LowPart37 band64LowPart38
private theorem band64LowPart36_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart36 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart37_ok,band64LowPart38_ok⟩

private def band64LowPart34 : Tree := .split .r band64LowPart35 band64LowPart36
private theorem band64LowPart34_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart34 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart35_ok,band64LowPart36_ok⟩

private def band64LowPart32 : Tree := .split .s band64LowPart33 band64LowPart34
private theorem band64LowPart32_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart32 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart33_ok,band64LowPart34_ok⟩

private def band64LowPart30 : Tree := .split .a band64LowPart31 band64LowPart32
private theorem band64LowPart30_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart30 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart31_ok,band64LowPart32_ok⟩

private def band64LowPart51 : Tree := centroidTree%
  "134342591"
private theorem band64LowPart51_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart51 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart29 : Tree := .split .r band64LowPart30 band64LowPart51
private theorem band64LowPart29_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart29 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart30_ok,band64LowPart51_ok⟩

private def band64LowPart27 : Tree := .split .s band64LowPart28 band64LowPart29
private theorem band64LowPart27_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart27 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart28_ok,band64LowPart29_ok⟩

private def band64LowPart25 : Tree := .split .a band64LowPart26 band64LowPart27
private theorem band64LowPart25_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart25 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart26_ok,band64LowPart27_ok⟩

private def band64LowPart23 : Tree := .split .s band64LowPart24 band64LowPart25
private theorem band64LowPart23_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart23 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart24_ok,band64LowPart25_ok⟩

private def band64LowPart21 : Tree := .split .a band64LowPart22 band64LowPart23
private theorem band64LowPart21_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart21 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart22_ok,band64LowPart23_ok⟩

private def band64LowPart53 : Tree := centroidTree%
  "2"
private theorem band64LowPart53_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart53 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart56 : Tree := centroidTree%
  "2"
private theorem band64LowPart56_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart56 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart60 : Tree := centroidTree%
  "6"
private theorem band64LowPart60_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart60 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart63 : Tree := centroidTree%
  "6"
private theorem band64LowPart63_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart63 ⟨⟨49/128,7/16⟩,⟨0,1/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart66 : Tree := centroidTree%
  "6 2 1 6 6 134343397 s 6 134343197 s 134343397 s a a r a s"
private theorem band64LowPart66_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart66 ⟨⟨49/128,105/256⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart67 : Tree := centroidTree%
  "1 1 6 134342693 134342693 a 134342795 134342795 a s a 6 134342895 a 134342995 134342995 a s 134342895 134342895 a 134342995 134342995 a s a s 134342693 134342693 a 134342795 1"
  "a s 134342895 1 a 1 s s 1 a a 134343097 134343097 a 134343197 134343197 a s 134343297 134343297 a 134343397 134343373 a s s 134343097 1 a 134343197 1 a"
  "s 1 s a 1 a s r r"
private theorem band64LowPart67_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart67 ⟨⟨105/256,7/16⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart65 : Tree := .split .a band64LowPart66 band64LowPart67
private theorem band64LowPart65_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart65 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart66_ok,band64LowPart67_ok⟩

private def band64LowPart69 : Tree := centroidTree%
  "1"
private theorem band64LowPart69_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart69 ⟨⟨49/128,7/16⟩,⟨1/8,3/16⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart71 : Tree := centroidTree%
  "6 2 6 1 6 134343741 a r s a s 6 134343597 s 134343683 s 134343597 134343615 s a 1 134343497 134343497 a r 1 134343557 134343487 a r s 134343565"
  "134343553 s s a a 1 6 6 134343847 a 134343905 134343835 a s s 134343799 134343731 a 134343789 134343719 a s 134343777 134343709 a 134343785 s s a 134343661 134343593 a"
  "134343669 s 134343659 s 134343543 a a r s"
private theorem band64LowPart71_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart71 ⟨⟨49/128,105/256⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart72 : Tree := centroidTree%
  "134343451 1 s 1 s 1 a 1 a 1 s"
private theorem band64LowPart72_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart72 ⟨⟨105/256,7/16⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart70 : Tree := .split .a band64LowPart71 band64LowPart72
private theorem band64LowPart70_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart70 ⟨⟨49/128,7/16⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart71_ok,band64LowPart72_ok⟩

private def band64LowPart68 : Tree := .split .r band64LowPart69 band64LowPart70
private theorem band64LowPart68_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart68 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart69_ok,band64LowPart70_ok⟩

private def band64LowPart64 : Tree := .split .s band64LowPart65 band64LowPart68
private theorem band64LowPart64_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart64 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart65_ok,band64LowPart68_ok⟩

private def band64LowPart62 : Tree := .split .r band64LowPart63 band64LowPart64
private theorem band64LowPart62_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart62 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart63_ok,band64LowPart64_ok⟩

private def band64LowPart76 : Tree := centroidTree%
  "6"
private theorem band64LowPart76_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart76 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart78 : Tree := centroidTree%
  "2"
private theorem band64LowPart78_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart78 ⟨⟨49/128,203/512⟩,⟨1/4,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart80 : Tree := centroidTree%
  "6 6 6 134343197 a 6 134343197 a r 6 134343197 a 6 134343197 a r r s a 6 134343297 134343297 a 134343297 134343297 a r 134343297 134343297 a 134343297 134343297"
  "a r r 134343397 134343397 a 134343397 134343397 a r 134343397 134343397 a 134343397 134343397 a r r s a s"
private theorem band64LowPart80_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart80 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart81 : Tree := centroidTree%
  "6 6 6 134343197 a 6 134343197 a r s a 6 134343297 134343297 a 134343297 134343297 a r 134343397 134343397 a 134343397 134343397 a r s a s 134343397 r"
private theorem band64LowPart81_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart81 ⟨⟨203/512,105/256⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart79 : Tree := .split .r band64LowPart80 band64LowPart81
private theorem band64LowPart79_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart79 ⟨⟨203/512,105/256⟩,⟨1/4,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart80_ok,band64LowPart81_ok⟩

private def band64LowPart77 : Tree := .split .a band64LowPart78 band64LowPart79
private theorem band64LowPart77_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart77 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart78_ok,band64LowPart79_ok⟩

private def band64LowPart75 : Tree := .split .s band64LowPart76 band64LowPart77
private theorem band64LowPart75_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart75 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart76_ok,band64LowPart77_ok⟩

private def band64LowPart86 : Tree := centroidTree%
  "6 134342693 134342795 s 6 134342693 s 6 134342693 s r 134342795 s r 134342795 a a"
private theorem band64LowPart86_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart86 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨7/8,225/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart87 : Tree := centroidTree%
  "6 134342895 a 6 134342895 a r 6 134342895 a 6 134342895 a r r 134342995 134342995 a 134342995 134342995 a r 134342995 134342995 a 134342995 134342995 a r r s 134342895"
  "134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s r a"
private theorem band64LowPart87_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart87 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨225/256,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart85 : Tree := .split .s band64LowPart86 band64LowPart87
private theorem band64LowPart85_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart85 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart86_ok,band64LowPart87_ok⟩

private def band64LowPart88 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s r 134342895"
  "134342895 a 134342895 134342895 a r 134342995 s 134342895 134342895 a 134342895 134342895 a r 134342995 s r s 134342693 134342693 a 134342693 134342693 a r 134342795 s 134342693 134342693 a 134342693"
  "134342693 a r 134342795 s r 134342995 s a"
private theorem band64LowPart88_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart88 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart84 : Tree := .split .a band64LowPart85 band64LowPart88
private theorem band64LowPart84_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart84 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart85_ok,band64LowPart88_ok⟩

private def band64LowPart91 : Tree := centroidTree%
  "134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s 134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s r 134343297"
  "134343297 a 134343297 134343297 a r 134343397 134343373 a 134343397 134343373 a r s 134343297 134343297 a 134343297 134343297 a r 134343397 134343373 a 134343397 134343373 a r s r s"
private theorem band64LowPart91_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart91 ⟨⟨105/256,427/1024⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart92 : Tree := centroidTree%
  "134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s 134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s r 134343335"
  "s"
private theorem band64LowPart92_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart92 ⟨⟨427/1024,217/512⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart90 : Tree := .split .a band64LowPart91 band64LowPart92
private theorem band64LowPart90_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart90 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart91_ok,band64LowPart92_ok⟩

private def band64LowPart93 : Tree := centroidTree%
  "134343197 134343081 a 134343197 134343081 a r 134343195 134343055 a 134343195 134343055 a r s"
private theorem band64LowPart93_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart93 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart89 : Tree := .split .a band64LowPart90 band64LowPart93
private theorem band64LowPart89_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart89 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart90_ok,band64LowPart93_ok⟩

private def band64LowPart83 : Tree := .split .s band64LowPart84 band64LowPart89
private theorem band64LowPart83_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart83 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart84_ok,band64LowPart89_ok⟩

private def band64LowPart96 : Tree := centroidTree%
  "6 6 134342693 s 6 134342693 s r 134342795 s 134342795 a a 134342795 r 6 134342895 a 6 134342895 a r 134342895 r 134342995 134342995 a 134342995 134342995 a r 134342995"
  "r s 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s 134342995 r a s"
private theorem band64LowPart96_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart96 ⟨⟨105/256,217/512⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart97 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 134342795 r 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 134342995 a r s 134342995 r"
  "s 134342693 134342693 a 134342693 134342693 a r 134342795 s 134342795 r 134342995 s a"
private theorem band64LowPart97_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart97 ⟨⟨217/512,7/16⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart95 : Tree := .split .a band64LowPart96 band64LowPart97
private theorem band64LowPart95_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart95 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart96_ok,band64LowPart97_ok⟩

private def band64LowPart98 : Tree := centroidTree%
  "134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s 134343197 r 134343297 134343297 a 134343297 134343297 a r 134343397 134343373 a 134343397 134343373 a r s"
  "134343397 r s 134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s 134343197 r 134343297 134343323 s 134343335 r s a 134343197 134343081 a 134343197 r"
  "134343195 134343055 a 134343237 r s a"
private theorem band64LowPart98_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart98 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart94 : Tree := .split .s band64LowPart95 band64LowPart98
private theorem band64LowPart94_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart94 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart95_ok,band64LowPart98_ok⟩

private def band64LowPart82 : Tree := .split .r band64LowPart83 band64LowPart94
private theorem band64LowPart82_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart82 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart83_ok,band64LowPart94_ok⟩

private def band64LowPart74 : Tree := .split .a band64LowPart75 band64LowPart82
private theorem band64LowPart74_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart74 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart75_ok,band64LowPart82_ok⟩

private def band64LowPart102 : Tree := centroidTree%
  "6 2 6 6 134343741 a 6 134343741 a r s 6 6 134343741 a 6 134343741 a r s r a s 6 134343597 s 6 134343597 s r 134343683 s"
  "134343597 134343615 s a 134343497 134343497 a 134343497 134343497 a r 134343557 134343487 a 134343557 134343487 a r s 134343497 134343497 a 134343497 134343497 a r 134343557 134343487 a 134343557 134343487 a"
  "r s r 134343565 134343553 s 134343565 134343553 s r s a a"
private theorem band64LowPart102_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart102 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart105 : Tree := centroidTree%
  "6 6 134343847 a 6 134343847 a r 134343905 134343835 a 134343905 134343835 a r s 6 134343847 a 6 134343847 a r 134343905 134343835 a 134343905 134343835 a r s r"
  "s"
private theorem band64LowPart105_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart105 ⟨⟨49/128,399/1024⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart106 : Tree := centroidTree%
  "134343799 134343731 a 134343799 134343731 a r 134343789 134343719 a 134343789 134343719 a r s 134343799 134343731 a 134343799 134343731 a r 134343789 134343719 a 134343789 134343719 a r s r 134343777"
  "134343709 a 134343777 134343709 a r 134343785 s 134343777 134343709 a 134343777 134343709 a r 134343785 s r s"
private theorem band64LowPart106_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart106 ⟨⟨399/1024,203/512⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart104 : Tree := .split .a band64LowPart105 band64LowPart106
private theorem band64LowPart104_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart104 ⟨⟨49/128,203/512⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart105_ok,band64LowPart106_ok⟩

private def band64LowPart107 : Tree := centroidTree%
  "134343661 134343593 a 134343661 134343593 a r 134343669 s 134343661 134343593 a 134343661 134343593 a r 134343669 s r 134343659 s 134343543 a"
private theorem band64LowPart107_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart107 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart103 : Tree := .split .a band64LowPart104 band64LowPart107
private theorem band64LowPart103_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart103 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart104_ok,band64LowPart107_ok⟩

private def band64LowPart101 : Tree := .split .s band64LowPart102 band64LowPart103
private theorem band64LowPart101_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart101 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart102_ok,band64LowPart103_ok⟩

private def band64LowPart108 : Tree := centroidTree%
  "134343451 134343429 134343361 a r 134343439 s 134343429 134343361 a 134343429 134343361 a r 134343439 s r 134343427 s 134343403 s 134343311 134343263 s a 134343171 134343031 a 134343171 134343031 a r"
  "134343147 134343005 a 134343147 134343005 a r s 134343121 134342979 a 134343121 134342979 a r 134343139 s s a"
private theorem band64LowPart108_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart108 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart100 : Tree := .split .a band64LowPart101 band64LowPart108
private theorem band64LowPart100_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart100 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart101_ok,band64LowPart108_ok⟩

private def band64LowPart111 : Tree := centroidTree%
  "6 2 6 6 134343741 a 134343797 r s 134343547 r a s 6 134343597 s 134343597 r 134343683 s 134343597 134343615 s a 134343497 134343497 a 134343497 134343497 a r 134343557"
  "134343487 a 134343577 r s 134343589 r 134343545 134343477 a 134343565 r 134343553 s 134343547 r s a a"
private theorem band64LowPart111_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart111 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart112 : Tree := centroidTree%
  "6 6 134343847 a 134343933 r 134343905 134343835 a 134343923 r s s 134343799 134343731 a 134343819 r 134343789 134343719 a 134343807 r s 134343777 134343709 a 134343797 r 134343785 s s"
  "a 134343661 134343593 a 134343681 r 134343669 s 134343659 s 134343543 a a 134343263 r"
private theorem band64LowPart112_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart112 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart110 : Tree := .split .s band64LowPart111 band64LowPart112
private theorem band64LowPart110_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart110 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart111_ok,band64LowPart112_ok⟩

private def band64LowPart113 : Tree := centroidTree%
  "134343429 134343361 a 134343429 134343361 a r 134343439 s 134343451 r 134343427 s 134343403 s 134343311 134343263 s a 134343171 134343031 a 134343213 r 134343147 134343005 a 134343187 r s 134343121 134342979"
  "a 134343163 r 134343139 s s a"
private theorem band64LowPart113_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart113 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart109 : Tree := .split .a band64LowPart110 band64LowPart113
private theorem band64LowPart109_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart109 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart110_ok,band64LowPart113_ok⟩

private def band64LowPart99 : Tree := .split .r band64LowPart100 band64LowPart109
private theorem band64LowPart99_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart99 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart100_ok,band64LowPart109_ok⟩

private def band64LowPart73 : Tree := .split .s band64LowPart74 band64LowPart99
private theorem band64LowPart73_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart73 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart74_ok,band64LowPart99_ok⟩

private def band64LowPart61 : Tree := .split .r band64LowPart62 band64LowPart73
private theorem band64LowPart61_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart61 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart62_ok,band64LowPart73_ok⟩

private def band64LowPart59 : Tree := .split .a band64LowPart60 band64LowPart61
private theorem band64LowPart59_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart59 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart60_ok,band64LowPart61_ok⟩

private def band64LowPart114 : Tree := centroidTree%
  "123225"
private theorem band64LowPart114_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart114 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart58 : Tree := .split .r band64LowPart59 band64LowPart114
private theorem band64LowPart58_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart58 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart59_ok,band64LowPart114_ok⟩

private def band64LowPart119 : Tree := centroidTree%
  "2 6 1 2 6 6 1 6 134343951 a r s 1 134344009 134343941 a r 1 134343999 134343931 a r s s a a 2 6 6 1 6 134344165"
  "a r s s a 1 6 134344059 a r 1 134344117 134344047 a r s 134344125 s 134344009 134343987 s a a s r r a"
private theorem band64LowPart119_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart119 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart121 : Tree := centroidTree%
  "2"
private theorem band64LowPart121_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart121 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart123 : Tree := centroidTree%
  "2 6 6 6 134343951 a 6 134343951 a r s 6 6 134343951 a 6 134343951 a r s r 134344009 134343941 a 134344009 134343941 a r 134343999 134343931 a 134343999"
  "134343931 a r s 134344009 134343941 a 134344009 134343941 a r 134343999 134343931 a 134343999 134343931 a r s r s 6 6 134343951 a 134344039 r s 124965 r 134344009 134343941"
  "a 134344029 r 134343999 134343931 a 134344019 r s 124679 r s r a a"
private theorem band64LowPart123_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart123 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart124 : Tree := centroidTree%
  "6 6 134344059 a 6 134344059 a r 134344117 134344047 a 134344117 134344047 a r s 6 134344059 a 6 134344059 a r 134344117 134344047 a 134344117 134344047 a r s r"
  "134344145 r 134344009 a a 2 6 6 134344165 a 6 134344165 a r s 6 6 134344165 a 6 134344165 a r s r 134344261 r a 134344125 134343987 a 134344125"
  "134343987 a r 134344161 r a s"
private theorem band64LowPart124_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart124 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart122 : Tree := .split .s band64LowPart123 band64LowPart124
private theorem band64LowPart122_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart122 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart123_ok,band64LowPart124_ok⟩

private def band64LowPart120 : Tree := .split .a band64LowPart121 band64LowPart122
private theorem band64LowPart120_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart120 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart121_ok,band64LowPart122_ok⟩

private def band64LowPart118 : Tree := .split .r band64LowPart119 band64LowPart120
private theorem band64LowPart118_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart118 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart119_ok,band64LowPart120_ok⟩

private def band64LowPart126 : Tree := centroidTree%
  "6 2 2 6 1 6 134344467 s r 134344457 s a a s 1 6 134344359 134344349 s s 134344241 134344223 s a 134344105 134343967 a 134344085 1 a s a"
  "134344339 134344203 a 134344321 134344183 a s 134344065 1 a 1 s a s r a r"
private theorem band64LowPart126_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart126 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart128 : Tree := centroidTree%
  "2 2 6 6 134344467 s 6 134344467 s r 134344457 s a a 134344443 r s"
private theorem band64LowPart128_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart128 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart129 : Tree := centroidTree%
  "6 134344359 134344349 s 134344359 134344349 s r s 134344377 r 134344241 134344223 s 134344241 r a 134344105 134343967 a 134344105 134343967 a r 134344085 134343947 a 134344085 134343947 a r s"
  "134344141 r a 134344339 134344203 a 134344339 134344203 a r 134344321 134344183 a 134344321 134344183 a r s 134344375 r 134344065 134343927 a 134344065 134343927 a r 134344045 134343905 a 134344045 134343905"
  "a r s 134344101 r a s"
private theorem band64LowPart129_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart129 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart127 : Tree := .split .a band64LowPart128 band64LowPart129
private theorem band64LowPart127_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart127 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart128_ok,band64LowPart129_ok⟩

private def band64LowPart125 : Tree := .split .r band64LowPart126 band64LowPart127
private theorem band64LowPart125_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart125 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart126_ok,band64LowPart127_ok⟩

private def band64LowPart117 : Tree := .split .s band64LowPart118 band64LowPart125
private theorem band64LowPart117_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart117 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart118_ok,band64LowPart125_ok⟩

private def band64LowPart131 : Tree := centroidTree%
  "6 6 1 134343893 134343825 a r 134343901 s r 134343891 s 134343871 s 134343775 1 s a 1 a r 1 a 1 1 a s"
private theorem band64LowPart131_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart131 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart134 : Tree := centroidTree%
  "134343893 134343825 a 134343893 134343825 a r 134343901 s 134343893 134343825 a 134343893 134343825 a r 134343901 s r 134343891 s 134343871 s 134343775 134343731 s a 134343637 134343497 a 134343637 134343497"
  "a r 134343613 134343473 a 134343613 134343473 a r s 134343591 134343451 a 134343591 134343451 a r 134343609 s s a 134343357 134343215 a 134343357 134343215 a r 134343373 s 134343349 s"
  "134343115 134343065 s a a"
private theorem band64LowPart134_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart134 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart135 : Tree := centroidTree%
  "134343829 134343689 a 134343829 134343689 a r 134343807 134343667 a 134343807 134343667 a r s 134343825 s 134343587 134343543 s a 134343303 134343015 a 134343257 134342967 a s a"
private theorem band64LowPart135_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart135 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart133 : Tree := .split .s band64LowPart134 band64LowPart135
private theorem band64LowPart133_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart133 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart134_ok,band64LowPart135_ok⟩

private def band64LowPart136 : Tree := centroidTree%
  "134343893 134343825 a 134343913 r 134343901 s 134343891 s 134343871 s 134343775 134343731 s a 134343637 134343497 a 134343613 134343473 a s 134343591 134343451 a 134343609 s s a 134343357 134343215 a"
  "134343373 s 134343349 s 134343115 134343065 s a a 134342693 r 134343941 134343383 a s"
private theorem band64LowPart136_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart136 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart132 : Tree := .split .r band64LowPart133 band64LowPart136
private theorem band64LowPart132_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart132 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart133_ok,band64LowPart136_ok⟩

private def band64LowPart130 : Tree := .split .r band64LowPart131 band64LowPart132
private theorem band64LowPart130_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart130 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart131_ok,band64LowPart132_ok⟩

private def band64LowPart116 : Tree := .split .a band64LowPart117 band64LowPart130
private theorem band64LowPart116_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart116 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart117_ok,band64LowPart130_ok⟩

private def band64LowPart137 : Tree := centroidTree%
  "120871"
private theorem band64LowPart137_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart137 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart115 : Tree := .split .r band64LowPart116 band64LowPart137
private theorem band64LowPart115_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart115 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart116_ok,band64LowPart137_ok⟩

private def band64LowPart57 : Tree := .split .s band64LowPart58 band64LowPart115
private theorem band64LowPart57_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart57 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart58_ok,band64LowPart115_ok⟩

private def band64LowPart55 : Tree := .split .a band64LowPart56 band64LowPart57
private theorem band64LowPart55_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart55 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart56_ok,band64LowPart57_ok⟩

private def band64LowPart140 : Tree := centroidTree%
  "2 2 2 1699495 6 1 2 136703897 a r 1 136310403 136703925 a r s r 6 1 136310429 136703951 a r 1 136310455 136703979 a r s r s 2"
  "136703897 a 136704203 r 136310403 136703925 a 136704229 r s 125015 r 136310429 136703951 a 136704255 r 136310455 136703979 a 134344807 r s 124427 r s r a a s a 118469"
  "r"
private theorem band64LowPart140_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart140 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart141 : Tree := centroidTree%
  "2 2 782669 a 2 782669 a r s 2 6 2 1306293 a r s 0 912989 1306335 a r 0 913029 1306379 a r s s 1699543 135917319 s 135917415"
  "s 134345013 134344983 s 1 s a a 2 2 1306293 a 123275 r s 135524627 s 135917271 123853 r 135917319 s 135917415 s 134345013 123853 r 134344983 s 134344953 s a"
  "a r a 116019 r"
private theorem band64LowPart141_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart141 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart139 : Tree := .split .s band64LowPart140 band64LowPart141
private theorem band64LowPart139_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart139 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart140_ok,band64LowPart141_ok⟩

private def band64LowPart145 : Tree := centroidTree%
  "6 1 2 2 134344693 a s 134344575 134344439 a 134344557 134344421 a s a 6 134344675 a 134344793 134344659 a s 134344539 134344403 a 134344523 134344385 a s a s 134344303"
  "134344165 a 134344283 1 a s 1 s 1 a a 134344777 134344641 a 134344761 134344625 a s 134344777 s 134344539 1 s a 1 a s r r 1 a"
private theorem band64LowPart145_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart145 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart149 : Tree := centroidTree%
  "2 2 134344693 a 2 134344693 a r 125869 r s 134344575 134344439 a 134344575 134344439 a r 134344557 134344421 a 134344557 134344421 a r s 134343879 r a 6 134344675 a"
  "6 134344675 a r 134344793 134344659 a 134344793 134344659 a r s 125585 r 134344539 134344403 a 134344539 134344403 a r 134344523 134344385 a 134344523 134344385 a r s 125585 r a"
  "s"
private theorem band64LowPart149_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart149 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart150 : Tree := centroidTree%
  "134344303 134344165 a 134344303 134344165 a r 134344283 134344145 a 134344283 134344145 a r s 134343879 r 134344301 134344283 s 125585 r s 134344063 134344023 s a"
private theorem band64LowPart150_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart150 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart148 : Tree := .split .a band64LowPart149 band64LowPart150
private theorem band64LowPart148_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart148 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart149_ok,band64LowPart150_ok⟩

private def band64LowPart151 : Tree := centroidTree%
  "134344777 134344641 a 134344809 r 134344761 134344625 a 134344793 r s 125015 r 134344777 124427 r s 134344539 134344521 s 125015 r 134344503 s a 134344263 134343983 a 125015 r 134344227 134343943"
  "a 124427 r s a"
private theorem band64LowPart151_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart151 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart147 : Tree := .split .s band64LowPart148 band64LowPart151
private theorem band64LowPart147_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart147 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart148_ok,band64LowPart151_ok⟩

private def band64LowPart152 : Tree := centroidTree%
  "134343783 134343499 a 134343857 r 134343741 134343453 a 134343313 r s 134343699 134343409 a 134342743 r 134343735 s s 134343209 134342917 a 134343291 r 134343245 s 134343199 s a"
private theorem band64LowPart152_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart152 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart146 : Tree := .split .a band64LowPart147 band64LowPart152
private theorem band64LowPart146_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart146 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart147_ok,band64LowPart152_ok⟩

private def band64LowPart144 : Tree := .split .r band64LowPart145 band64LowPart146
private theorem band64LowPart144_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart144 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart145_ok,band64LowPart146_ok⟩

private def band64LowPart153 : Tree := centroidTree%
  "118469"
private theorem band64LowPart153_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart153 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart143 : Tree := .split .r band64LowPart144 band64LowPart153
private theorem band64LowPart143_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart143 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart144_ok,band64LowPart153_ok⟩

private def band64LowPart154 : Tree := centroidTree%
  "1 134344743 134344469 a 123853 r 134344711 134344433 a 123275 r s 134344679 134344399 a 122697 r 134344713 s s 134344189 134343905 a 123853 r 134344223 s 134344187 s a r 1"
  "134343693 134343107 a r 1 134343611 134343015 a r s a 116019 r"
private theorem band64LowPart154_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart154 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart142 : Tree := .split .s band64LowPart143 band64LowPart154
private theorem band64LowPart142_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart142 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart143_ok,band64LowPart154_ok⟩

private def band64LowPart138 : Tree := .split .a band64LowPart139 band64LowPart142
private theorem band64LowPart138_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart138 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart139_ok,band64LowPart142_ok⟩

private def band64LowPart54 : Tree := .split .s band64LowPart55 band64LowPart138
private theorem band64LowPart54_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart54 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart55_ok,band64LowPart138_ok⟩

private def band64LowPart52 : Tree := .split .a band64LowPart53 band64LowPart54
private theorem band64LowPart52_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart52 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart53_ok,band64LowPart54_ok⟩

private def band64LowPart20 : Tree := .split .s band64LowPart21 band64LowPart52
private theorem band64LowPart20_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart20 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart21_ok,band64LowPart52_ok⟩

private def band64LowPart159 : Tree := centroidTree%
  "121543 119823 120689 1 121543 121543 121117 121331 134339271 s 121331 134339271 s r s a a r s 1 120689 120257 120689 134338417 a 120689 134338417 a r s a r"
  "1 121117 134338845 a 121117 134338845 a r r 1 134339271 134339271 a 134339271 134339271 a r r s 1 134338845 134338845 a 134338845 134338845 a r 134339271 134339271 a 134339271 134339271"
  "a r s r a s a s a"
private theorem band64LowPart159_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart159 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart163 : Tree := centroidTree%
  "123223"
private theorem band64LowPart163_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart163 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart165 : Tree := centroidTree%
  "122389 1 a 122389 121967 122389 122179 122389 134340117 a 122389 134340117 a r s 122179 122389 134340117 a 122389 134340117 a r s r a s a r"
private theorem band64LowPart165_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart165 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart167 : Tree := centroidTree%
  "1"
private theorem band64LowPart167_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart167 ⟨⟨63/128,35/64⟩,⟨0,1/4⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart169 : Tree := centroidTree%
  "122807 123015 123223 134340951 a 123223 134340951 a r 123223 134340951 a 123223 134340951 a r r s 134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r"
  "s 134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s r a s"
private theorem band64LowPart169_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart169 ⟨⟨63/128,133/256⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart170 : Tree := centroidTree%
  "122599 134340535 134340535 a 134340535 134340535 a r s 122599 134340535 134340535 a 134340535 134340535 a r s r 134340743 134340743 a 134340743 134340743 a r 134340951 s 134340743 134340743 a 134340743"
  "134340743 a r 134340951 s r s 134340327 134340327 a 134340327 134340327 a r 134340535 134340535 a 134340535 134340535 a r s 134340327 134340327 a 134340327 134340327 a r 134340535 134340535 a"
  "134340535 134340535 a r s r 134340951 s a"
private theorem band64LowPart170_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart170 ⟨⟨133/256,35/64⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart168 : Tree := .split .a band64LowPart169 band64LowPart170
private theorem band64LowPart168_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart168 ⟨⟨63/128,35/64⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart169_ok,band64LowPart170_ok⟩

private def band64LowPart166 : Tree := .split .r band64LowPart167 band64LowPart168
private theorem band64LowPart166_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart166 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart167_ok,band64LowPart168_ok⟩

private def band64LowPart164 : Tree := .split .s band64LowPart165 band64LowPart166
private theorem band64LowPart164_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart164 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart165_ok,band64LowPart166_ok⟩

private def band64LowPart162 : Tree := .split .a band64LowPart163 band64LowPart164
private theorem band64LowPart162_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart162 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart163_ok,band64LowPart164_ok⟩

private def band64LowPart173 : Tree := centroidTree%
  "6 1 123637 124049 123843 1 1 a s a s 123431 1 s 1 s 1 a a 1 1 124151 124253 134341981 a s 124151 1 a 1 s a"
  "134342083 134342083 a 134342185 1 a s 1 a s r r 1 1 a 1 s s 1 a 1 a s r r"
private theorem band64LowPart173_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart173 ⟨⟨7/16,63/128⟩,⟨0,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart177 : Tree := centroidTree%
  "123637"
private theorem band64LowPart177_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart177 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart179 : Tree := centroidTree%
  "124049"
private theorem band64LowPart179_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart179 ⟨⟨7/16,231/512⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart181 : Tree := centroidTree%
  "123843 123945 134341777 134341777 a 134341777 134341777 a r s 123945 134341777 134341777 a 134341777 134341777 a r s r 134341673 134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777"
  "a r s 134341673 134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777 a r s r a s"
private theorem band64LowPart181_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart181 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart182 : Tree := centroidTree%
  "123843 123945 134341777 134341777 a 134341777 134341777 a r s 123945 134341777 134341777 a 134341777 r s r 134341673 134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777 a r"
  "s 134341673 134341673 a 134341673 r 134341777 134341777 a 134341777 r s r a s"
private theorem band64LowPart182_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart182 ⟨⟨231/512,119/256⟩,⟨3/8,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart180 : Tree := .split .r band64LowPart181 band64LowPart182
private theorem band64LowPart180_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart180 ⟨⟨231/512,119/256⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart181_ok,band64LowPart182_ok⟩

private def band64LowPart178 : Tree := .split .a band64LowPart179 band64LowPart180
private theorem band64LowPart178_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart178 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart179_ok,band64LowPart180_ok⟩

private def band64LowPart176 : Tree := .split .s band64LowPart177 band64LowPart178
private theorem band64LowPart176_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart176 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart177_ok,band64LowPart178_ok⟩

private def band64LowPart184 : Tree := centroidTree%
  "123637 123431 123533 123637 134341365 a 123637 134341365 a r s 123533 123637 134341365 a 123637 134341365 a r s r s 123431 123533 123637 134341365 a 123637 134341365 a r s"
  "123533 123637 134341365 a 134341365 r s r s r a 123431 134341159 a 123431 134341159 a r 123431 134341159 a 123431 134341159 a r r 134341365 134341365 a 134341365 134341365 a"
  "r 134341365 134341365 a 134341365 134341365 a r r s a"
private theorem band64LowPart184_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart184 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart186 : Tree := centroidTree%
  "123739 134341467 a 123739 134341467 a r 134341571 134341571 a 134341571 134341571 a r s 123739 134341467 a 123739 134341467 a r 134341571 134341571 a 134341571 134341571 a r s r 134341777"
  "s 123739 134341467 a 123739 134341467 a r 134341571 134341571 a 134341571 134341571 a r s 123739 134341467 a 134341467 r 134341571 134341571 a 134341571 r s r 134341777 s r 134341571"
  "134341777 s 134341571 134341777 s r a"
private theorem band64LowPart186_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart186 ⟨⟨119/256,245/512⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart187 : Tree := centroidTree%
  "134341571 134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a r s 134341571 134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a r s r"
private theorem band64LowPart187_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart187 ⟨⟨245/512,63/128⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart185 : Tree := .split .a band64LowPart186 band64LowPart187
private theorem band64LowPart185_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart185 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart186_ok,band64LowPart187_ok⟩

private def band64LowPart183 : Tree := .split .s band64LowPart184 band64LowPart185
private theorem band64LowPart183_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart183 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart184_ok,band64LowPart185_ok⟩

private def band64LowPart175 : Tree := .split .a band64LowPart176 band64LowPart183
private theorem band64LowPart175_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart175 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart176_ok,band64LowPart183_ok⟩

private def band64LowPart192 : Tree := centroidTree%
  "124253 134342185 s 124151 134341981 s 124151 134341981 s r 134342185 s a 124151 134341879 a 124151 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 124151 134341879 a 124151"
  "134341879 a r 134341981 134341981 a 134341981 134341981 a r s r 134342083 134342083 a 134342083 134342083 a r 134342185 134342185 a 134342185 134342185 a r s 134342083 134342083 a 134342083 134342083"
  "a r 134342185 134342185 a 134342185 134342185 a r s r s a"
private theorem band64LowPart192_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart192 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart193 : Tree := centroidTree%
  "134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s r 134342083"
  "134342185 s 134342083 134342185 s r s 134341981 134342185 s a"
private theorem band64LowPart193_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart193 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart191 : Tree := .split .a band64LowPart192 band64LowPart193
private theorem band64LowPart191_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart191 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart192_ok,band64LowPart193_ok⟩

private def band64LowPart195 : Tree := centroidTree%
  "124253 134342185 s 124151 134341981 s 134342185 s a 124151 134341879 a 124151 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134342083 134342083 a 134342083 134342083 a r 134342185"
  "134342185 a 134342185 134342185 a r s s a 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134342083 134342185 s s 134341981 134342185 s a"
  "a"
private theorem band64LowPart195_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart195 ⟨⟨7/16,119/256⟩,⟨3/8,7/16⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart196 : Tree := centroidTree%
  "124151 124253 134341981 a s 124151 134341879 a 134341981 134341981 a s a 134342083 134342083 a 134342185 134342185 a s 134342083 134342083 a 134342185 134342185 a s a s 134341879 134341879 a"
  "134341981 134341981 a s 134342083 134342185 s s 134341981 134342185 s a a 134342185 r"
private theorem band64LowPart196_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart196 ⟨⟨7/16,119/256⟩,⟨7/16,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart194 : Tree := .split .r band64LowPart195 band64LowPart196
private theorem band64LowPart194_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart194 ⟨⟨7/16,119/256⟩,⟨3/8,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart195_ok,band64LowPart196_ok⟩

private def band64LowPart190 : Tree := .split .r band64LowPart191 band64LowPart194
private theorem band64LowPart190_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart190 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart191_ok,band64LowPart194_ok⟩

private def band64LowPart199 : Tree := centroidTree%
  "134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s 134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s r 134342491"
  "134342591 s 134342491 134342591 s r s 134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s 134342389 r 134342491 134342591 s 134342591 r s r"
private theorem band64LowPart199_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart199 ⟨⟨7/16,455/1024⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart200 : Tree := centroidTree%
  "134342287 134342389 s 134342287 134342389 s r 134342591 s 134342287 134342389 s 134342389 r 134342591 s r"
private theorem band64LowPart200_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart200 ⟨⟨455/1024,231/512⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart198 : Tree := .split .a band64LowPart199 band64LowPart200
private theorem band64LowPart198_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart198 ⟨⟨7/16,231/512⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart199_ok,band64LowPart200_ok⟩

private def band64LowPart201 : Tree := centroidTree%
  "134342389 134342389 a 134342389 134342389 a r 134342591 134342591 a 134342591 134342591 a r s 134342389 134342389 a 134342389 134342389 a r 134342591 134342591 a 134342591 r s r"
private theorem band64LowPart201_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart201 ⟨⟨231/512,119/256⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart197 : Tree := .split .a band64LowPart198 band64LowPart201
private theorem band64LowPart197_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart197 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart198_ok,band64LowPart201_ok⟩

private def band64LowPart189 : Tree := .split .s band64LowPart190 band64LowPart197
private theorem band64LowPart189_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart189 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart190_ok,band64LowPart197_ok⟩

private def band64LowPart203 : Tree := centroidTree%
  "134341981 134341981 a 134341981 134341981 a r 134342185 134342185 a 134342185 134342185 a r s 134341981 134341981 a 134341981 134341981 a r 134342185 134342185 a 134342185 134342185 a r s r 134342389"
  "134342343 a 134342389 134342343 a r 134342457 134342315 a 134342457 134342315 a r s 134342389 134342343 a 134342389 134342343 a r 134342457 134342315 a 134342501 r s r s"
private theorem band64LowPart203_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart203 ⟨⟨119/256,245/512⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart204 : Tree := centroidTree%
  "134341981 134341981 a 134341981 134341981 a r 134342185 134342087 a 134342185 134342087 a r s 134341981 134341981 a 134341981 134341981 a r 134342185 134342087 a 134342185 134342087 a r s r 134342247"
  "134342217 s 134342247 134342217 s r s"
private theorem band64LowPart204_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart204 ⟨⟨245/512,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart202 : Tree := .split .a band64LowPart203 band64LowPart204
private theorem band64LowPart202_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart202 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart203_ok,band64LowPart204_ok⟩

private def band64LowPart188 : Tree := .split .a band64LowPart189 band64LowPart202
private theorem band64LowPart188_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart188 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart189_ok,band64LowPart202_ok⟩

private def band64LowPart174 : Tree := .split .s band64LowPart175 band64LowPart188
private theorem band64LowPart174_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart174 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart175_ok,band64LowPart188_ok⟩

private def band64LowPart172 : Tree := .split .r band64LowPart173 band64LowPart174
private theorem band64LowPart172_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart172 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart173_ok,band64LowPart174_ok⟩

private def band64LowPart207 : Tree := centroidTree%
  "1"
private theorem band64LowPart207_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart207 ⟨⟨63/128,35/64⟩,⟨0,1/4⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart210 : Tree := centroidTree%
  "134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s 134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s r 134341571"
  "134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a r s 134341571 134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a r s r s"
private theorem band64LowPart210_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart210 ⟨⟨63/128,259/512⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart211 : Tree := centroidTree%
  "134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s 134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s r 134341777"
  "s"
private theorem band64LowPart211_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart211 ⟨⟨259/512,133/256⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart209 : Tree := .split .a band64LowPart210 band64LowPart211
private theorem band64LowPart209_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart209 ⟨⟨63/128,133/256⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart210_ok,band64LowPart211_ok⟩

private def band64LowPart212 : Tree := centroidTree%
  "134341365 134341295 a 134341365 134341295 a r 134341515 134341225 a 134341515 134341225 a r s"
private theorem band64LowPart212_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart212 ⟨⟨133/256,35/64⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart208 : Tree := .split .a band64LowPart209 band64LowPart212
private theorem band64LowPart208_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart208 ⟨⟨63/128,35/64⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart209_ok,band64LowPart212_ok⟩

private def band64LowPart206 : Tree := .split .r band64LowPart207 band64LowPart208
private theorem band64LowPart206_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart206 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart207_ok,band64LowPart208_ok⟩

private def band64LowPart213 : Tree := centroidTree%
  "1 134342023 134341737 a 134342023 134341737 a r r 1 134341961 134341671 a 134341961 134341671 a r r s 1 134341447 134341157 a 134341447 134341157 a r 134341381 134341087 a 134341381 134341087"
  "a r s r a"
private theorem band64LowPart213_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart213 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart205 : Tree := .split .s band64LowPart206 band64LowPart213
private theorem band64LowPart205_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart205 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart206_ok,band64LowPart213_ok⟩

private def band64LowPart171 : Tree := .split .a band64LowPart172 band64LowPart205
private theorem band64LowPart171_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart171 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart172_ok,band64LowPart205_ok⟩

private def band64LowPart161 : Tree := .split .s band64LowPart162 band64LowPart171
private theorem band64LowPart161_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart161 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart162_ok,band64LowPart171_ok⟩

private def band64LowPart217 : Tree := centroidTree%
  "1 121967 122179 134339907 a 122179 134339907 a r 134340117 s 122179 134339907 a 122179 134339907 a r 134340117 s r s 121755 134339695 s 121755 134339695 s r 134340117 s a"
  "134339695 134339695 a 134339695 134339695 a r 134340117 134340117 a 134340117 134340117 a r s a r"
private theorem band64LowPart217_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart217 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart218 : Tree := centroidTree%
  "1 134340535 134340535 a 134340535 134340535 a r r 1 134340951 134340791 a 134340951 134340791 a r r s 1 134340535 134340291 a 134340535 134340291 a r 134340501 134340209 a 134340501 134340209"
  "a r s r a"
private theorem band64LowPart218_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart218 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart216 : Tree := .split .s band64LowPart217 band64LowPart218
private theorem band64LowPart216_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart216 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart217_ok,band64LowPart218_ok⟩

private def band64LowPart219 : Tree := centroidTree%
  "1 134341007 134340717 a 134341007 134340717 a r 134340935 134340641 a 134340935 134340641 a r s r 1 134340863 134340567 a 134340863 134340567 a r 134340893 s r s 1 134340425 134340129"
  "a 134340425 134340129 a r 134340451 s r 134340375 s a"
private theorem band64LowPart219_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart219 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart215 : Tree := .split .s band64LowPart216 band64LowPart219
private theorem band64LowPart215_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart215 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart216_ok,band64LowPart219_ok⟩

private def band64LowPart220 : Tree := centroidTree%
  "1 134339695 134339695 a 134339695 134339695 a r 134340081 134339791 a 134340081 134339791 a r s r 1 134339999 134339705 a 134339999 134339705 a r 134340023 s r s 1 134339587 134339297"
  "a 134339587 134339297 a r 134339499 134339205 a 134339499 134339205 a r s r 1 134339521 134339433 s r s a 1 134339941 134339347 a r 1 134339777 134339171 a r s"
  "s"
private theorem band64LowPart220_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart220 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart214 : Tree := .split .a band64LowPart215 band64LowPart220
private theorem band64LowPart214_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart214 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart215_ok,band64LowPart220_ok⟩

private def band64LowPart160 : Tree := .split .a band64LowPart161 band64LowPart214
private theorem band64LowPart160_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart160 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart161_ok,band64LowPart214_ok⟩

private def band64LowPart158 : Tree := .split .s band64LowPart159 band64LowPart160
private theorem band64LowPart158_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart158 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart159_ok,band64LowPart160_ok⟩

private def band64LowPart225 : Tree := centroidTree%
  "118945 1 119823 119385 134337551 134337551 a 134337551 134337551 a r s a r s"
private theorem band64LowPart225_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart225 ⟨⟨21/32,91/128⟩,⟨0,1/2⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart226 : Tree := centroidTree%
  "1 134337985 134337985 a 134337985 134337985 a r 134338417 134338417 a 134338417 134338417 a r s r 1 134337985 134337985 a 134337985 134337985 a r 134338417 134338417 a 134338417 134338417 a r"
  "s r a 1 134338845 134338845 a 134338845 134338845 a r 134339097 134338805 a 134339097 134338805 a r s r 1 134338613 134338321 a 134338613 134338321 a r 134338629 s r a"
  "s"
private theorem band64LowPart226_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart226 ⟨⟨21/32,91/128⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart224 : Tree := .split .s band64LowPart225 band64LowPart226
private theorem band64LowPart224_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart224 ⟨⟨21/32,91/128⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart225_ok,band64LowPart226_ok⟩

private def band64LowPart227 : Tree := centroidTree%
  "118945 1 118503 134336673 134336673 a 134336673 134336673 a r s r a 1 134337113 134337113 a 134337113 134337113 a r 134337551 134337551 a 134337551 134337551 a r s r 1 134337113"
  "134337113 a 134337113 134337113 a r 134337551 134337481 a 134337551 134337481 a r s r a s 1 134337985 134337949 a 134337985 134337949 a r 134338251 s r 134338145 s 1 134337779"
  "134337669 s r 134337559 s a s"
private theorem band64LowPart227_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart227 ⟨⟨91/128,49/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart223 : Tree := .split .a band64LowPart224 band64LowPart227
private theorem band64LowPart223_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart223 ⟨⟨21/32,49/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart224_ok,band64LowPart227_ok⟩

private def band64LowPart228 : Tree := centroidTree%
  "1 134336231 134336231 a 134336231 134336231 a r 134336673 134336673 a 134336673 134336673 a r s r 1 134337113 134337315 s r s 1 134336231 134336231 a 134336231 134336231 a r 134336673"
  "s r 134336855 s a 1 134337197 134336611 a r 1 134336965 134336369 a r s s 1 134336533 134335961 a r 1 134336277 134335693 a r s 1 134336021 134335427 a"
  "r 1 134335765 134335159 a r s s a"
private theorem band64LowPart228_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart228 ⟨⟨49/64,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart222 : Tree := .split .a band64LowPart223 band64LowPart228
private theorem band64LowPart222_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart222 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart223_ok,band64LowPart228_ok⟩

private def band64LowPart229 : Tree := centroidTree%
  "1 134339117 134339023 s r 134338931 s 134338529 134338333 s a 1 134338743 134338135 a r 1 134338557 134337937 a r s s 1 134337937 134337339 a r 1 134337727 134337117 a"
  "r s 1 134337519 134336897 a r 134337559 s s a 1 134336733 134336125 a r 134336757 s 134336529 s 134335775 134335523 s 134335273 s a a"
private theorem band64LowPart229_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart229 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart221 : Tree := .split .s band64LowPart222 band64LowPart229
private theorem band64LowPart221_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart221 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart222_ok,band64LowPart229_ok⟩

private def band64LowPart157 : Tree := .split .a band64LowPart158 band64LowPart221
private theorem band64LowPart157_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart157 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart158_ok,band64LowPart221_ok⟩

private def band64LowPart236 : Tree := centroidTree%
  "1 134342795 134342967 s 134342795 134342967 s r 134342941 s 134342853 134342799 s a 134342711 134342571 a 134342711 134342571 a r 134342685 134342543 a 134342685 134342543 a r s 134342711 134342571 a"
  "134342755 r 134342685 134342543 a 134342727 r s r 134342701 134342673 s 134342701 134342673 s r s a 134342473 134342445 s 134342473 134342445 s r 134342417 s 134342187 a a r"
private theorem band64LowPart236_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart236 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart237 : Tree := centroidTree%
  "1 134342931 134342905 s 134342931 134342905 s r 134342879 s r 134342647 a 1 134342359 134342069 a 134342359 134342069 a r 134342303 134342009 a 134342303 134342009 a r s r a"
private theorem band64LowPart237_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart237 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart235 : Tree := .split .s band64LowPart236 band64LowPart237
private theorem band64LowPart235_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart235 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart236_ok,band64LowPart237_ok⟩

private def band64LowPart238 : Tree := centroidTree%
  "1 134342829 134342539 a 134342829 134342539 a r 134342777 134342485 a 134342777 134342485 a r s r 1 134342725 134342431 a 134342811 r 134342761 s r s 1 134342247 134341951 a 134342247"
  "134341951 a r 134342281 s r 134342225 s a"
private theorem band64LowPart238_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart238 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart234 : Tree := .split .s band64LowPart235 band64LowPart238
private theorem band64LowPart234_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart234 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart235_ok,band64LowPart238_ok⟩

private def band64LowPart239 : Tree := centroidTree%
  "1 134341899 134341607 a 134341899 134341607 a r 134341837 134341543 a 134341837 134341543 a r s r 1 134341775 134341479 a 134341775 134341479 a r 134341809 s r s 1 134341313 134341017"
  "a 134341313 134341017 a r 134341345 s r 134341279 s a 1 134341749 134341147 a r 1 134341627 134341015 a r s s"
private theorem band64LowPart239_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart239 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart233 : Tree := .split .a band64LowPart234 band64LowPart239
private theorem band64LowPart233_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart233 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart234_ok,band64LowPart239_ok⟩

private def band64LowPart240 : Tree := centroidTree%
  "134340821 134340679 s 134340537 s 134340221 134339915 s a 1 134339613 134338997 a r 1 134339449 134338821 a r s 134339509 134339349 s s a"
private theorem band64LowPart240_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart240 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart232 : Tree := .split .a band64LowPart233 band64LowPart240
private theorem band64LowPart232_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart232 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart233_ok,band64LowPart240_ok⟩

private def band64LowPart241 : Tree := centroidTree%
  "1 134342709 134342113 a r 1 134342609 134342003 a r s 1 134342507 134341891 a r 0 134342405 134341779 a r s s 1 134341505 134340883 a r 1 134341383 134340751 a"
  "r s 134341459 s a 134340463 134339189 a 134340185 134338869 a s a"
private theorem band64LowPart241_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart241 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart231 : Tree := .split .s band64LowPart232 band64LowPart241
private theorem band64LowPart231_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart231 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart232_ok,band64LowPart241_ok⟩

private def band64LowPart242 : Tree := centroidTree%
  "134338607 134338425 s 134338243 s 134337353 134336945 s a 134336075 134334773 a 134335619 116543 a s a 134337879 134336535 a 134337515 134336127 a s 117437 1 a 0 s a s"
private theorem band64LowPart242_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart242 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart230 : Tree := .split .a band64LowPart231 band64LowPart242
private theorem band64LowPart230_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart230 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart231_ok,band64LowPart242_ok⟩

private def band64LowPart156 : Tree := .split .s band64LowPart157 band64LowPart230
private theorem band64LowPart156_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart156 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart157_ok,band64LowPart230_ok⟩

private def band64LowPart247 : Tree := centroidTree%
  "121543 119823 120689 121543 121543 121117 121331 134339271 s s a a s 120689 120257 120689 134338417 a s a 121117 134338845 a 134339271 134339271 a s 134338845 134338845 a 134339271 134339271"
  "a s a s a 120367 r s a"
private theorem band64LowPart247_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart247 ⟨⟨7/16,21/32⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart248 : Tree := centroidTree%
  "123223 122389 121967 134340117 s a 134340951 s a 121967 121755 134339695 s a 134339695 134339695 a a 134339695 134339695 a 134339695 a a 134339695 r 134340117 134340117 a s 134340951 s"
  "a 117955 r 134342591 134341653 a s"
private theorem band64LowPart248_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart248 ⟨⟨7/16,21/32⟩,⟨1/2,3/4⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart246 : Tree := .split .s band64LowPart247 band64LowPart248
private theorem band64LowPart246_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart246 ⟨⟨7/16,21/32⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart247_ok,band64LowPart248_ok⟩

private def band64LowPart249 : Tree := centroidTree%
  "110045"
private theorem band64LowPart249_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart249 ⟨⟨7/16,21/32⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart245 : Tree := .split .r band64LowPart246 band64LowPart249
private theorem band64LowPart245_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart245 ⟨⟨7/16,21/32⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart246_ok,band64LowPart249_ok⟩

private def band64LowPart254 : Tree := centroidTree%
  "118945 119823 119385 134337551 134337551 a 134337551 r s a s 118945 118503 134336673 134336673 a 134336673 r s a 134337113 134337113 a 134337113 r 134337551 134337551 a 134337551 r s 134337113"
  "134337113 a 134337113 r 134337551 134337481 a 134337551 r s a s a"
private theorem band64LowPart254_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart254 ⟨⟨21/32,49/64⟩,⟨1/2,3/4⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart255 : Tree := centroidTree%
  "134337985 134337985 a 134338417 134338417 a s 134337985 134337985 a 134338417 134338417 a s a 134338845 134338845 a 134339097 134338805 a s 134338613 134338321 a 134338629 s a s 134337985 134337949 a"
  "134338251 s 134338145 s 134337779 134337669 s 134337559 s a a 134338095 r"
private theorem band64LowPart255_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart255 ⟨⟨21/32,49/64⟩,⟨1/2,3/4⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart253 : Tree := .split .s band64LowPart254 band64LowPart255
private theorem band64LowPart253_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart253 ⟨⟨21/32,49/64⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart254_ok,band64LowPart255_ok⟩

private def band64LowPart256 : Tree := centroidTree%
  "134336231 134336231 a 134336231 r 134336673 134336673 a 134336673 r s 134337113 134337315 s s 134336231 134336231 a 134336231 r 134336673 s 134336855 s a 134336533 134335961 a 134336277 134335693 a s"
  "a 134337197 134336611 a 134336965 134336369 a s 134336021 134335427 a 134335765 134335159 a s a s"
private theorem band64LowPart256_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart256 ⟨⟨49/64,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart252 : Tree := .split .a band64LowPart253 band64LowPart256
private theorem band64LowPart252_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart252 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart253_ok,band64LowPart256_ok⟩

private def band64LowPart257 : Tree := centroidTree%
  "134339117 134338529 a 134339153 s 134338971 s 134338171 134337763 s a 134336983 134335775 a 134337017 s a"
private theorem band64LowPart257_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart257 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart251 : Tree := .split .s band64LowPart252 band64LowPart257
private theorem band64LowPart251_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart251 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart252_ok,band64LowPart257_ok⟩

private def band64LowPart258 : Tree := centroidTree%
  "110045"
private theorem band64LowPart258_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart258 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart250 : Tree := .split .r band64LowPart251 band64LowPart258
private theorem band64LowPart250_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart250 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart251_ok,band64LowPart258_ok⟩

private def band64LowPart244 : Tree := .split .a band64LowPart245 band64LowPart250
private theorem band64LowPart244_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart244 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart245_ok,band64LowPart250_ok⟩

private def band64LowPart259 : Tree := centroidTree%
  "134340953 134339823 a"
private theorem band64LowPart259_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart259 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart243 : Tree := .split .s band64LowPart244 band64LowPart259
private theorem band64LowPart243_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart243 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart244_ok,band64LowPart259_ok⟩

private def band64LowPart155 : Tree := .split .r band64LowPart156 band64LowPart243
private theorem band64LowPart155_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart155 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart156_ok,band64LowPart243_ok⟩

private def band64LowPart19 : Tree := .split .a band64LowPart20 band64LowPart155
private theorem band64LowPart19_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart19 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart20_ok,band64LowPart155_ok⟩

private def band64LowPart3 : Tree := .split .s band64LowPart4 band64LowPart19
private theorem band64LowPart3_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart4_ok,band64LowPart19_ok⟩

private def band64LowPart263 : Tree := centroidTree%
  "67219349"
private theorem band64LowPart263_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart263 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart267 : Tree := centroidTree%
  "114381 112461 67223245 67222293 1 67223245 134332109 a r s a s a"
private theorem band64LowPart267_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart267 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart269 : Tree := centroidTree%
  "67225109 1 67225567 134334431 a 67225567 134334431 a r 134334885 s r 1 134334431 134334885 s r a 1 134335665 134335099 a r s s 67224183 1 67224647 134333973 s r 1"
  "134333511 134333973 s r a s 1 134334833 134334271 a r 1 134334529 134333955 a r s s a"
private theorem band64LowPart269_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart269 ⟨⟨7/8,63/64⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart270 : Tree := centroidTree%
  "1 67223715 134333047 s r 134333047 a 1 134333973 134333481 a r s 1 134333707 134333141 a r 1 134333379 134332799 a r s s 1 134333047 134332729 a r 1 134332923"
  "134332363 a r s 1 134332571 134331999 a r 0 134332217 134331633 a r s s a"
private theorem band64LowPart270_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart270 ⟨⟨63/64,35/32⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart268 : Tree := .split .a band64LowPart269 band64LowPart270
private theorem band64LowPart268_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart268 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart269_ok,band64LowPart270_ok⟩

private def band64LowPart266 : Tree := .split .s band64LowPart267 band64LowPart268
private theorem band64LowPart266_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart266 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart267_ok,band64LowPart268_ok⟩

private def band64LowPart272 : Tree := centroidTree%
  "67221325 1 1 a s 67221325 67222293 134332109 134332017 a s 67222293 134331157 a 134331477 134330933 a s a s r 67221325 1 134330817 134330283 a r 0 134330387 67220977 a r"
  "s s 67220345 0 134330189 134329675 a r s 0 134329747 67220345 a r 0 67220429 67219879 a r s s a a"
private theorem band64LowPart272_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart272 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart273 : Tree := centroidTree%
  "1 134332179 134331627 a r 0 134331801 134331237 a r s 0 134331423 67221983 a r 134331341 s s 0 134331073 134330517 a r 0 134330671 67221237 a r s 134330565 134330169"
  "s s a 0 67221095 67220537 a r 134329831 s 1 a 1 1 a s a"
private theorem band64LowPart273_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart273 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart271 : Tree := .split .s band64LowPart272 band64LowPart273
private theorem band64LowPart271_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart271 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart272_ok,band64LowPart273_ok⟩

private def band64LowPart265 : Tree := .split .a band64LowPart266 band64LowPart271
private theorem band64LowPart265_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart265 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart266_ok,band64LowPart271_ok⟩

private def band64LowPart276 : Tree := centroidTree%
  "114381 112461 67223245 67222293 67223245 134332109 a 83747 r s a s a"
private theorem band64LowPart276_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart276 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart277 : Tree := centroidTree%
  "67225109 67224183 67224647 134333973 s 134333511 134333973 s a s a 67225567 134334431 a 134334431 r 134334885 s 134334431 134334885 s a 134335665 134335099 a s 134334833 134334271 a 134334529 134333955 a"
  "s a s 98925 r 67223715 134333047 s 134333047 a 134333973 134333481 a s 134333047 134332729 a 134332923 134332363 a s a 134333707 134333141 a 134333379 134332799 a s 134332571 134331999 a"
  "134332217 134331633 a s a s 102567 r a"
private theorem band64LowPart277_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart277 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart275 : Tree := .split .s band64LowPart276 band64LowPart277
private theorem band64LowPart275_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart275 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart276_ok,band64LowPart277_ok⟩

private def band64LowPart279 : Tree := centroidTree%
  "67221325 67222293 134332109 134332017 a 85311 r s 67222293 134331157 a 81307 r 134331477 134330933 a 86917 r s a s 67221325 67220345 134330189 134329675 a 78151 r s a 134330817 134330283"
  "a 82841 r 134330387 67220977 a 88567 r s 134329747 67220345 a 84421 r 67220429 67219879 a 90255 r s a s a"
private theorem band64LowPart279_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart279 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart280 : Tree := centroidTree%
  "134332179 134331627 a 134331801 134331237 a s 134331073 134330517 a 134330671 67221237 a s a 134331423 67221983 a 134331341 s 134330565 134330169 s a s 67221095 67220537 a 134329831 s 134329139 67219829"
  "s a 134329409 67220123 s 67219381 a s a 67219385 r"
private theorem band64LowPart280_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart280 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart278 : Tree := .split .s band64LowPart279 band64LowPart280
private theorem band64LowPart278_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart278 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart279_ok,band64LowPart280_ok⟩

private def band64LowPart274 : Tree := .split .a band64LowPart275 band64LowPart278
private theorem band64LowPart274_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart274 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart275_ok,band64LowPart278_ok⟩

private def band64LowPart264 : Tree := .split .r band64LowPart265 band64LowPart274
private theorem band64LowPart264_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart264 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart265_ok,band64LowPart274_ok⟩

private def band64LowPart262 : Tree := .split .s band64LowPart263 band64LowPart264
private theorem band64LowPart262_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart262 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart263_ok,band64LowPart264_ok⟩

private def band64LowPart283 : Tree := centroidTree%
  "67215195 67219349 67217307 67218335 0 67219229 67218723 a r 0 67218215 67217707 a r a s 67218335 67219229 67218723 a 67557 r 67218215 67217707 a 68849 r a s r s a"
  "s"
private theorem band64LowPart283_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart283 ⟨⟨21/16,49/32⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart284 : Tree := centroidTree%
  "67215195 67217307 0 67217779 67217283 a r 67217495 s 67217779 67217283 a 60793 r 67217495 s r 67217079 67216477 s 67217079 67216477 s r a s 67216261 67216713 s 67216261 67216713 s"
  "r 67216261 67215741 s 67216261 67215741 s r a 67216085 67215087 a 67216085 67215087 a r s a s"
private theorem band64LowPart284_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart284 ⟨⟨49/32,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart282 : Tree := .split .a band64LowPart283 band64LowPart284
private theorem band64LowPart282_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart282 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart283_ok,band64LowPart284_ok⟩

private def band64LowPart287 : Tree := centroidTree%
  "67220345 67220285 s 0 67219849 67220003 s r 67219757 s a 0 67219805 67219265 a r 0 1 67218773 a r s s 0 67219733 67219217 a r 0 67219229 67218699 a"
  "r s 67219025 67218527 s s a 0 67218699 67218179 a r 67218469 s 67217957 67217409 s a 67217945 67216859 a s a 67219155 67218029 a 67218211 67217033 a s 67216897 67215759"
  "a 67215849 105797 a s a s"
private theorem band64LowPart287_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart287 ⟨⟨21/16,49/32⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart288 : Tree := centroidTree%
  "67216919 67215877 a 67215769 67214673 a s 67214829 67213779 a 67214215 s a 67215265 0 s 0 a s"
private theorem band64LowPart288_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart288 ⟨⟨49/32,7/4⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart286 : Tree := .split .a band64LowPart287 band64LowPart288
private theorem band64LowPart286_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart286 ⟨⟨21/16,7/4⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart287_ok,band64LowPart288_ok⟩

private def band64LowPart290 : Tree := centroidTree%
  "67220345 67220285 s 67219849 67220003 s 72729 r 67219757 s a 67219733 67219217 a 74101 r 67219229 67218699 a 81179 r s a 67219805 67219265 a 86045 r 67219327 67218773 a 91981"
  "r s 67219025 67218527 s a s 67218699 67218179 a 75531 r 67218469 s 67217957 67217409 s a 67217945 67216859 a s a 67219155 67218029 a 67218211 67217033 a s 67216897 67215759"
  "a 67215849 105797 a s a s"
private theorem band64LowPart290_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart290 ⟨⟨21/16,49/32⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart291 : Tree := centroidTree%
  "67216919 67215877 a 67215769 67214673 a s 67214829 67213779 a 67214215 s a 67215265 67214143 s 67212991 a s"
private theorem band64LowPart291_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart291 ⟨⟨49/32,7/4⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart289 : Tree := .split .a band64LowPart290 band64LowPart291
private theorem band64LowPart289_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart289 ⟨⟨21/16,7/4⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart290_ok,band64LowPart291_ok⟩

private def band64LowPart285 : Tree := .split .r band64LowPart286 band64LowPart289
private theorem band64LowPart285_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart285 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart286_ok,band64LowPart289_ok⟩

private def band64LowPart281 : Tree := .split .s band64LowPart282 band64LowPart285
private theorem band64LowPart281_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart281 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart282_ok,band64LowPart285_ok⟩

private def band64LowPart261 : Tree := .split .a band64LowPart262 band64LowPart281
private theorem band64LowPart261_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart261 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart262_ok,band64LowPart281_ok⟩

private def band64LowPart296 : Tree := centroidTree%
  "1 134335387 134334807 a r 1 134335107 134334517 a r s 1 134334827 134334225 a r 134334821 s s 1 134334225 134333639 a r 1 134333921 134333323 a r s 134333897 134333599"
  "s s a 0 134333051 134332459 a r 134333009 s 134332687 134332363 s s 134332155 134331809 s 134331461 s a a 134334547 134333301 a 134333997 134332705 a s 134332041 1 a 1"
  "1 a s a s"
private theorem band64LowPart296_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart296 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart297 : Tree := centroidTree%
  "134330969 1 a 1 1 a s 1 1 a 1 0 a s s 1 1 a 1 1 a s 1 0 a 0 s s a"
private theorem band64LowPart297_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart297 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart295 : Tree := .split .a band64LowPart296 band64LowPart297
private theorem band64LowPart295_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart295 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart296_ok,band64LowPart297_ok⟩

private def band64LowPart298 : Tree := centroidTree%
  "108403 107173 a 67216993 s 0 s 67215479 0 s a 0 a"
private theorem band64LowPart298_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart298 ⟨⟨21/16,7/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart294 : Tree := .split .a band64LowPart295 band64LowPart298
private theorem band64LowPart294_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart294 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart295_ok,band64LowPart298_ok⟩

private def band64LowPart301 : Tree := centroidTree%
  "134335387 134334807 a 134335107 134334517 a s 134334225 134333639 a 134333921 134333323 a s a 134334827 134334225 a 134334821 s 134333897 134333599 s a s 134333051 134332459 a 134333009 s 134332687 134332363"
  "s s 134332155 134331809 s 134331461 s a a 134335071 134332617 a s 134330969 134329773 a 134330225 111251 a s 67219703 67218489 a 109995 108731 a s a 134331231 s a"
private theorem band64LowPart301_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart301 ⟨⟨7/8,21/16⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart302 : Tree := centroidTree%
  "108403 107173 a 67216993 s 107211 s 67215479 104577 s a 104157 101677 a 101913 0 a s a"
private theorem band64LowPart302_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart302 ⟨⟨21/16,7/4⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart300 : Tree := .split .a band64LowPart301 band64LowPart302
private theorem band64LowPart300_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart300 ⟨⟨7/8,7/4⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart301_ok,band64LowPart302_ok⟩

private def band64LowPart303 : Tree := centroidTree%
  "134327773"
private theorem band64LowPart303_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart303 ⟨⟨7/8,7/4⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart299 : Tree := .split .r band64LowPart300 band64LowPart303
private theorem band64LowPart299_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart299 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart300_ok,band64LowPart303_ok⟩

private def band64LowPart293 : Tree := .split .r band64LowPart294 band64LowPart299
private theorem band64LowPart293_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart293 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart294_ok,band64LowPart299_ok⟩

private def band64LowPart304 : Tree := centroidTree%
  "115721 1 a 134334015 r 1 1 a 134333487 r s 0 134332959 r 0 134332431 r s s 1 0 a 134331371 r 113021 s 112399 s a 110937 108177 a"
  "109499 106543 a s a 105377 102539 a 105023 s 101197 a a"
private theorem band64LowPart304_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart304 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart292 : Tree := .split .s band64LowPart293 band64LowPart304
private theorem band64LowPart292_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart292 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart293_ok,band64LowPart304_ok⟩

private def band64LowPart260 : Tree := .split .s band64LowPart261 band64LowPart292
private theorem band64LowPart260_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart260 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart261_ok,band64LowPart292_ok⟩

private def band64LowPart2 : Tree := .split .a band64LowPart3 band64LowPart260
private theorem band64LowPart2_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart3_ok,band64LowPart260_ok⟩

private def band64LowPart0 : Tree := .split .s band64LowPart1 band64LowPart2
private theorem band64LowPart0_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart1_ok,band64LowPart2_ok⟩

private def band64LowPart307 : Tree := centroidTree%
  "67188041"
private theorem band64LowPart307_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart307 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart309 : Tree := centroidTree%
  "67210737 67200619 67205909 67210737 67208375 67210737 67209569 67209739 s 67209569 67209739 s r a s a 67208375 67209569 67208903 s 67209569 67208903 s r 67209093 a s 67208375 67208281 0 a 67208281"
  "67207467 a r s a a s s a"
private theorem band64LowPart309_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart309 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart312 : Tree := centroidTree%
  "67200619"
private theorem band64LowPart312_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart312 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart314 : Tree := centroidTree%
  "67205909 67207155 0 s 67207155 0 s a 0 0 a s 0 0 a 0 s a 67207155 67207763 s 67207155 67206975 s a 67206653 67205839 a s 67207155 67206187 s"
  "67206589 67205397 s a 67205023 67204207 a s a 0 r r s"
private theorem band64LowPart314_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart314 ⟨⟨21/8,91/32⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart315 : Tree := centroidTree%
  "67205909 67203329 0 0 a s a 0 0 a 0 s 0 a s 67205909 67203329 67204635 67205571 s 67204635 67204835 s a s a 67205827 67205063 a 67204299 67203533 a"
  "a 67203969 67202339 a s s 0 r r"
private theorem band64LowPart315_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart315 ⟨⟨91/32,49/16⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart313 : Tree := .split .a band64LowPart314 band64LowPart315
private theorem band64LowPart313_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart313 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart314_ok,band64LowPart315_ok⟩

private def band64LowPart311 : Tree := .split .s band64LowPart312 band64LowPart313
private theorem band64LowPart311_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart311 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart312_ok,band64LowPart313_ok⟩

private def band64LowPart316 : Tree := centroidTree%
  "67200619 67203329 0 0 a s 67203329 0 s a 0 0 a s 0 0 a 0 s 0 s 0 a a 67203329 67204635 0 s 67204635 0 s a"
  "67204001 0 s 0 a a 0 r s 67202769 67202003 a 0 s 0 0 a 0 s a s 0 67200267 0 s 0 a s a 0 r 0"
  "r r s"
private theorem band64LowPart316_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart316 ⟨⟨49/16,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart310 : Tree := .split .a band64LowPart311 band64LowPart316
private theorem band64LowPart310_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart310 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart311_ok,band64LowPart316_ok⟩

private def band64LowPart308 : Tree := .split .a band64LowPart309 band64LowPart310
private theorem band64LowPart308_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart308 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart309_ok,band64LowPart310_ok⟩

private def band64LowPart306 : Tree := .split .s band64LowPart307 band64LowPart308
private theorem band64LowPart306_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart306 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart307_ok,band64LowPart308_ok⟩

private def band64LowPart322 : Tree := centroidTree%
  "67215195 67213009 67214111 67214277 s 67214107 67213347 s a s a 67215447 67214767 s 67214087 s 67214497 67213083 s a 67213543 67212587 a 67212693 s a s 67213009 67213201 67212295 a s"
  "67211883 67212225 s 67211883 67211341 s a 67211385 67210475 a s a 67211629 67210669 a 67210689 s 67210321 0 s a s a"
private theorem band64LowPart322_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart322 ⟨⟨7/4,35/16⟩,⟨0,1/2⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart323 : Tree := centroidTree%
  "67215195 67213009 67214111 67214277 s 67214107 67213347 s a s a 67215447 67214767 s 67214087 s 67214497 67213083 s a 67213543 67212587 a 67212693 s a s 67213009 67213201 67212295 a s"
  "67211883 67212225 s 67211883 67211341 s a 67211385 67210475 a s a 67211629 67210669 a 67210689 s 67210321 67208675 s a s a"
private theorem band64LowPart323_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart323 ⟨⟨7/4,35/16⟩,⟨1/2,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart321 : Tree := .split .r band64LowPart322 band64LowPart323
private theorem band64LowPart321_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart321 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart322_ok,band64LowPart323_ok⟩

private def band64LowPart324 : Tree := centroidTree%
  "67213357 0 s 67211259 a 0 s 0 0 a 0 s a 67213357 67212027 s 67211259 a 67210699 67208391 a s 67209151 67207031 a 67206071 94875 a s a r"
private theorem band64LowPart324_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart324 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart320 : Tree := .split .s band64LowPart321 band64LowPart324
private theorem band64LowPart320_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart320 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart321_ok,band64LowPart324_ok⟩

private def band64LowPart325 : Tree := centroidTree%
  "67211349 67210489 a 67209563 0 a s 67209629 67208765 a 0 s a 0 0 a s 0 0 a 0 s 0 s 0 a a 0 0 a s 67211349"
  "67210489 a 67209563 67208649 a s 67209629 67208765 a 67208339 s a 67208405 67206481 a s 67207901 67207037 a 67206517 s 67206761 67204687 s a 67204551 67202613 a s a 67204901 67202763"
  "a 67202847 s 67201995 67198199 s a s r"
private theorem band64LowPart325_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart325 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart319 : Tree := .split .a band64LowPart320 band64LowPart325
private theorem band64LowPart319_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart319 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart320_ok,band64LowPart325_ok⟩

private def band64LowPart326 : Tree := centroidTree%
  "0 0 a 99177 96659 a 98049 s 95509 s 67204495 0 s a 90611 85541 a 0 s a r"
private theorem band64LowPart326_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart326 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart318 : Tree := .split .s band64LowPart319 band64LowPart326
private theorem band64LowPart318_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart318 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart319_ok,band64LowPart326_ok⟩

private def band64LowPart327 : Tree := centroidTree%
  "0 0 a 0 s 0 s 0 a 0 0 a 0 s a 67205035 67202853 s 67203305 a 67200671 67198725 a s 67201571 67199833 a 67198099 s a 67197735 67193451"
  "a s 67198091 67196347 a 67194221 s 67194601 67192851 a 67190327 s a 67189141 0 a s a r 0 0 a s"
private theorem band64LowPart327_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart327 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band64LowPart317 : Tree := .split .a band64LowPart318 band64LowPart327
private theorem band64LowPart317_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart317 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart318_ok,band64LowPart327_ok⟩

private def band64LowPart305 : Tree := .split .s band64LowPart306 band64LowPart317
private theorem band64LowPart305_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowPart305 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart306_ok,band64LowPart317_ok⟩

def band64LowTree : Tree := .split .a band64LowPart0 band64LowPart305
private theorem band64LowTree_ok : accepts sharedFloor WideLog.register (1/16) band64Low band64LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band64LowPart0_ok,band64LowPart305_ok⟩

theorem band64Low_checked : check sharedFloor WideLog.register (1/16) band64Low band64LowTree band64Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band64LowTree_ok⟩

def band64Atlas : Atlas := .split 4 band64High band64HighTree (.low band64Low band64LowTree)

theorem band64_valid : band64Atlas.ValidWith (check sharedFloor WideLog.register) band64Range 1 := by
  exact ⟨by decide +kernel,by decide +kernel,band64High_checked,by decide +kernel,band64Low_checked⟩

end Borcea.FiniteExclusions.CriticalCover
