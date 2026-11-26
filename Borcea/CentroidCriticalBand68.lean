import Borcea.CentroidCriticalTable

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def band68Range : Range := ⟨68,71,49,7/2,21218/10000⟩

def band68High : Band := ⟨67,70,10649/10000,42166/10000⟩

private def band68HighPart1 : Tree := centroidTree%
  "101873"
private theorem band68HighPart1_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart4 : Tree := centroidTree%
  "0 110485 118057 114381 118057 116245 118057 117157 0 134335785 r s a 114893 r s a s a s a"
private theorem band68HighPart4_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart8 : Tree := centroidTree%
  "0 2 2 2 2 124049 6 124457 0 6 6 a r s a 6 134342591 a r s a s a s a"
private theorem band68HighPart8_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart8 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart10 : Tree := centroidTree%
  "2"
private theorem band68HighPart10_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart10 ⟨⟨0,7/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart13 : Tree := centroidTree%
  "2"
private theorem band68HighPart13_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart13 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart16 : Tree := centroidTree%
  "2 2 2 0 2 6 a r s s a 0 2 6 a r 0 6 6 a r s 0 6 6 a r 0 6 6 a r"
  "s s 0 6 6 a r 0 6 0 a r s 0 6 0 a r 1 s s a a"
private theorem band68HighPart16_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart16 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart17 : Tree := centroidTree%
  "2 0 2 6 a r 0 2 6 a r s s 0 6 6 a r 0 6 6 a r s 0 6 6 a r 0 6 6"
  "a r s s a 0 6 6 a r 0 6 0 a r s 1 s 0 a a"
private theorem band68HighPart17_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart17 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart15 : Tree := .split .s band68HighPart16 band68HighPart17
private theorem band68HighPart15_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart15 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart16_ok,band68HighPart17_ok⟩

private def band68HighPart18 : Tree := centroidTree%
  "2 134344195 s 2 134344553 a 134344989 134344481 a s s 134343397 134343397 a 134344105 134343567 a s 134344023 134343475 a 134343941 134343383 a s s a 122097 r"
private theorem band68HighPart18_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart18 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart14 : Tree := .split .r band68HighPart15 band68HighPart18
private theorem band68HighPart14_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart14 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart15_ok,band68HighPart18_ok⟩

private def band68HighPart12 : Tree := .split .a band68HighPart13 band68HighPart14
private theorem band68HighPart12_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart12 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart13_ok,band68HighPart14_ok⟩

private def band68HighPart22 : Tree := centroidTree%
  "2 2 2 0 2 6 a r s 0 2 6 a r 0 6 6 a r s s a a"
private theorem band68HighPart22_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart22 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart23 : Tree := centroidTree%
  "2 2 2 0 2 782185 a r s s a 1044271 0 6 0 2 6 a r s r 0 0 6 6 a r 135786447 s r s 135786491"
  "0 s s a 0 6 6 a r 0 6 0 a r s 0 0 0 a r 0 s s a a"
private theorem band68HighPart23_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart23 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart21 : Tree := .split .s band68HighPart22 band68HighPart23
private theorem band68HighPart21_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart21 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart22_ok,band68HighPart23_ok⟩

private def band68HighPart24 : Tree := centroidTree%
  "0 6 6 a r 0 6 6 a r s 0 6 6 a r 0 6 0 a r s s 0 6 0 a r 0 0 0 a"
  "r s 0 s a 0 a 1 0 a s"
private theorem band68HighPart24_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart24 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart20 : Tree := .split .a band68HighPart21 band68HighPart24
private theorem band68HighPart20_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart20 ⟨⟨7/32,7/16⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart21_ok,band68HighPart24_ok⟩

private def band68HighPart25 : Tree := centroidTree%
  "2 134344923 a 134344791 134344791 134344791 a 134344725 134344725 134344691 0 r s a s a s 134344923 134344407 a 134344857 134344333 a s 134343857 134343291 a 134343775 134343199 a s a"
  "134344791 134344261 a 134344725 134344625 134344277 a s 134344115 134343825 a 134343945 134343597 a s a s 134343693 134343107 a 134343611 134343569 s 134343015 a s a s 121805 r a"
private theorem band68HighPart25_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart25 ⟨⟨7/32,7/16⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart19 : Tree := .split .r band68HighPart20 band68HighPart25
private theorem band68HighPart19_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart19 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart20_ok,band68HighPart25_ok⟩

private def band68HighPart11 : Tree := .split .s band68HighPart12 band68HighPart19
private theorem band68HighPart11_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart12_ok,band68HighPart19_ok⟩

private def band68HighPart9 : Tree := .split .a band68HighPart10 band68HighPart11
private theorem band68HighPart9_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart9 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart10_ok,band68HighPart11_ok⟩

private def band68HighPart7 : Tree := .split .s band68HighPart8 band68HighPart9
private theorem band68HighPart7_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart7 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart8_ok,band68HighPart9_ok⟩

private def band68HighPart26 : Tree := centroidTree%
  "114747 0 114143 0 134331557 a s a s"
private theorem band68HighPart26_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart26 ⟨⟨0,7/16⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart6 : Tree := .split .r band68HighPart7 band68HighPart26
private theorem band68HighPart6_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart7_ok,band68HighPart26_ok⟩

private def band68HighPart30 : Tree := centroidTree%
  "121543 119823 121543 120689 0 134339271 134339271 a r s a 114601 r s a"
private theorem band68HighPart30_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart30 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart32 : Tree := centroidTree%
  "123223 122389 1 134340951 134340951 a r s a 114435 r 123637 0 6 6 a r s 0 6 0 a r 0 6 0 a r s s 0 0"
  "0 a r 0 s 0 s a 0 a 134341777 134341777 a 134342591 134342591 a s 134341777 134341675 a 134342113 134341543 a s a r 114289 r s"
private theorem band68HighPart32_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart32 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart33 : Tree := centroidTree%
  "0 0 a 134340117 134340117 a 134340951 134340681 a s 134340117 134339697 a 134340311 s a r 114435 r 0 134341107 134340529 a 134341159 s r 0 134340151 r 0 134339991 r"
  "s a 114289 r s"
private theorem band68HighPart33_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart33 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart31 : Tree := .split .a band68HighPart32 band68HighPart33
private theorem band68HighPart31_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart31 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart32_ok,band68HighPart33_ok⟩

private def band68HighPart29 : Tree := .split .s band68HighPart30 band68HighPart31
private theorem band68HighPart29_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart29 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart30_ok,band68HighPart31_ok⟩

private def band68HighPart35 : Tree := centroidTree%
  "0 119823 134338417 134338417 a 134339271 s s 118945 134337551 s 134338581 s a r 114747 r 0 134336673 r 0 134337551 r s 0 134337439 r 0 134337211 r s s"
  "0 134336673 r 0 134336527 r s 0 134336275 r 0 134336025 r s s a 114747 r a"
private theorem band68HighPart35_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart35 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart36 : Tree := centroidTree%
  "0 134339335 r 0 134339153 r s 0 134338971 r 0 134338789 r s s 0 134338171 r 0 134337967 r s 134337763 134337559 s s a 0 134336983 r 134336757 s"
  "134335775 134335523 s a 134336529 134335273 a s a 114435 r"
private theorem band68HighPart36_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart36 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart34 : Tree := .split .s band68HighPart35 band68HighPart36
private theorem band68HighPart34_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart34 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart35_ok,band68HighPart36_ok⟩

private def band68HighPart28 : Tree := .split .a band68HighPart29 band68HighPart34
private theorem band68HighPart28_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart28 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart29_ok,band68HighPart34_ok⟩

private def band68HighPart39 : Tree := centroidTree%
  "1 0 a 134343117 134342559 a 134343015 134342449 a s 134341991 134341411 a 134342051 s a r 114143 r 0 134342913 134342337 a 134342811 134342225 a s r 0 134341933 r 0"
  "134341813 r s a 113977 r s 0 134341019 r 0 134340881 r s 0 134340741 r 0 134340603 r s s 0 134339831 r 0 134339671 r s 134339509 s a"
  "114143 r a"
private theorem band68HighPart39_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart39 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart40 : Tree := centroidTree%
  "134338607 134338425 s 134337353 a 134338243 134336945 a s 134336075 117045 a 0 0 a s a 114143 r"
private theorem band68HighPart40_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart40 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart38 : Tree := .split .a band68HighPart39 band68HighPart40
private theorem band68HighPart38_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart38 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart39_ok,band68HighPart40_ok⟩

private def band68HighPart42 : Tree := centroidTree%
  "0 134342709 134342113 a 134342609 134342003 a s 134341695 134341383 134340751 a s a 134340463 134339189 a a r 113829 r 134337879 0 a 113829 r 0 113829 r a a"
private theorem band68HighPart42_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart42 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart44 : Tree := centroidTree%
  "0 134342507 134341891 a 134342405 0 a s 0 a 134339395 r 134340185 134340047 s 134338869 a a r 0 0 a a"
private theorem band68HighPart44_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart44 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart45 : Tree := centroidTree%
  "134331409 134331409 a 86917 0 0 63755 0 s a 63755 63623 0 s 63623 63559 0 s 63559 0 s a s a s 63755 63623 63559 63525 0 r s"
  "63559 63525 0 r s a s 63623 63559 63525 0 r s 63559 63525 0 r s a s a s a a a r r"
private theorem band68HighPart45_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart45 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart43 : Tree := .split .r band68HighPart44 band68HighPart45
private theorem band68HighPart43_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart43 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart44_ok,band68HighPart45_ok⟩

private def band68HighPart41 : Tree := .split .s band68HighPart42 band68HighPart43
private theorem band68HighPart41_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart41 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart42_ok,band68HighPart43_ok⟩

private def band68HighPart37 : Tree := .split .s band68HighPart38 band68HighPart41
private theorem band68HighPart37_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart37 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart38_ok,band68HighPart41_ok⟩

private def band68HighPart27 : Tree := .split .s band68HighPart28 band68HighPart37
private theorem band68HighPart27_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart27 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart28_ok,band68HighPart37_ok⟩

private def band68HighPart5 : Tree := .split .a band68HighPart6 band68HighPart27
private theorem band68HighPart5_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart6_ok,band68HighPart27_ok⟩

private def band68HighPart3 : Tree := .split .s band68HighPart4 band68HighPart5
private theorem band68HighPart3_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart4_ok,band68HighPart5_ok⟩

private def band68HighPart48 : Tree := centroidTree%
  "67219349 67223245 0 116245 134333973 a 134335785 134335091 a s r 115057 r 67224183 0 134333973 r s 0 134333975 r 0 134333653 r s s 0 134333047 r 0 134333197 r"
  "s 0 134332849 r 0 134332503 r s s a 134332785 r a s 0 67221325 0 0 a s 0 s 134334419 r 67221325 134331097 134330033 a s 134330813 134329995 s"
  "s a r 134333077 r a s"
private theorem band68HighPart48_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart48 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart49 : Tree := centroidTree%
  "67215195 67219349 67217307 67219349 67218335 0 s 134327921 r a s a 67217307 0 0 a s 0 0 a 0 s a 134328213 r a s 0 67220345 67220573 s 67220021"
  "0 s a 67220101 0 a s r 0 0 a 0 s a 0 0 a s 134331435 r 0 134326371 r 67216385 s 67215265 s 67215441 67214215 s 67212991 s"
  "a a s"
private theorem band68HighPart49_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart49 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart47 : Tree := .split .a band68HighPart48 band68HighPart49
private theorem band68HighPart47_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart47 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart48_ok,band68HighPart49_ok⟩

private def band68HighPart53 : Tree := centroidTree%
  "0 134335643 r 0 134335369 r s 0 134334493 r 0 134334195 r s a 0 134335095 r 134334821 s 134333897 134333599 s a s 134334547 134333301 a 116269 0 a s"
  "s 0 134333331 r 134333009 s 134332155 134331809 s a 134332687 0 a s 0 0 a 0 s s a 134332475 r"
private theorem band68HighPart53_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart53 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart54 : Tree := centroidTree%
  "0 0 a 134331541 r 0 134330823 r s 0 134329177 r 0 134328359 r s a 0 134330103 r 111655 s 109813 a s"
private theorem band68HighPart54_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart54 ⟨⟨35/32,21/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart52 : Tree := .split .a band68HighPart53 band68HighPart54
private theorem band68HighPart52_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart52 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart53_ok,band68HighPart54_ok⟩

private def band68HighPart55 : Tree := centroidTree%
  "67217911 108129 s 106615 a 107211 104577 a s 104157 101677 a 67212195 s a"
private theorem band68HighPart55_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart55 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart51 : Tree := .split .a band68HighPart52 band68HighPart55
private theorem band68HighPart51_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart51 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart52_ok,band68HighPart55_ok⟩

private def band68HighPart57 : Tree := centroidTree%
  "0 0 a 0 s 0 a 0 a"
private theorem band68HighPart57_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart57 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart59 : Tree := centroidTree%
  "134331871"
private theorem band68HighPart59_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart59 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart61 : Tree := centroidTree%
  "134331557"
private theorem band68HighPart61_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart61 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart64 : Tree := centroidTree%
  "134331409"
private theorem band68HighPart64_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart64 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart66 : Tree := centroidTree%
  "134331337"
private theorem band68HighPart66_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart66 ⟨⟨7/8,21/16⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart68 : Tree := centroidTree%
  "86821"
private theorem band68HighPart68_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart68 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart71 : Tree := centroidTree%
  "134304501"
private theorem band68HighPart71_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart71 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart73 : Tree := centroidTree%
  "63559 63525 4 r s 63559 63525 4 r s a 63559 63525 4 r s 63559 63525 4 r s a a 63559 63525 4 r s 63559 63525 4 r"
  "s a 63559 63525 4 r s 63559 63525 4 r s a a a"
private theorem band68HighPart73_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart73 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart74 : Tree := centroidTree%
  "63559 63525 4 r s 63559 63525 4 r s a 63559 0 4 r s 63559 0 4 r s a a 63559 0 4 r s 63559 0 4 r"
  "s a 63559 0 4 r s 63559 0 s a a a"
private theorem band68HighPart74_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart74 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart72 : Tree := .split .a band68HighPart73 band68HighPart74
private theorem band68HighPart72_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart72 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart73_ok,band68HighPart74_ok⟩

private def band68HighPart70 : Tree := .split .r band68HighPart71 band68HighPart72
private theorem band68HighPart70_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart70 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart71_ok,band68HighPart72_ok⟩

private def band68HighPart75 : Tree := centroidTree%
  "0 63559 0 s 0 a r 0 a 0 a 0 a"
private theorem band68HighPart75_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart75 ⟨⟨35/32,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart69 : Tree := .split .a band68HighPart70 band68HighPart75
private theorem band68HighPart69_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart69 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart70_ok,band68HighPart75_ok⟩

private def band68HighPart67 : Tree := .split .s band68HighPart68 band68HighPart69
private theorem band68HighPart67_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart67 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart68_ok,band68HighPart69_ok⟩

private def band68HighPart65 : Tree := .split .r band68HighPart66 band68HighPart67
private theorem band68HighPart65_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart65 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart66_ok,band68HighPart67_ok⟩

private def band68HighPart63 : Tree := .split .s band68HighPart64 band68HighPart65
private theorem band68HighPart63_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart63 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart64_ok,band68HighPart65_ok⟩

private def band68HighPart76 : Tree := centroidTree%
  "0 0 a"
private theorem band68HighPart76_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart76 ⟨⟨21/16,7/4⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart62 : Tree := .split .a band68HighPart63 band68HighPart76
private theorem band68HighPart62_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart62 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart63_ok,band68HighPart76_ok⟩

private def band68HighPart60 : Tree := .split .s band68HighPart61 band68HighPart62
private theorem band68HighPart60_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart60 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart61_ok,band68HighPart62_ok⟩

private def band68HighPart58 : Tree := .split .s band68HighPart59 band68HighPart60
private theorem band68HighPart58_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart58 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart59_ok,band68HighPart60_ok⟩

private def band68HighPart56 : Tree := .split .r band68HighPart57 band68HighPart58
private theorem band68HighPart56_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart56 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart57_ok,band68HighPart58_ok⟩

private def band68HighPart50 : Tree := .split .s band68HighPart51 band68HighPart56
private theorem band68HighPart50_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart50 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart51_ok,band68HighPart56_ok⟩

private def band68HighPart46 : Tree := .split .s band68HighPart47 band68HighPart50
private theorem band68HighPart46_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart46 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart47_ok,band68HighPart50_ok⟩

private def band68HighPart2 : Tree := .split .a band68HighPart3 band68HighPart46
private theorem band68HighPart2_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart3_ok,band68HighPart46_ok⟩

private def band68HighPart0 : Tree := .split .s band68HighPart1 band68HighPart2
private theorem band68HighPart0_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart1_ok,band68HighPart2_ok⟩

private def band68HighPart78 : Tree := centroidTree%
  "67188041 67200619 67210737 67210737 67205909 67208375 0 134319313 r s 67208375 67208835 s a s a a 67205909 67208375 67207217 s 0 134316747 r 67205595 s a 0 134315231 r 67203969 s"
  "67204845 67202339 s a a s 67203329 0 0 r s 67203323 67200707 s s 67203329 0 0 r s 67201797 67199071 s s a 67203329 0 0 r s 0 0"
  "r 67201681 s a 67200267 67198737 a s a a a s s"
private theorem band68HighPart78_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart78 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart81 : Tree := centroidTree%
  "67215195 67213009 0 s a 0 0 a s 134328213 r 67213009 0 134322633 r s 67213009 67211967 s a 67212229 67210321 a s a 67213357 67211259 a 67210699 99527 a s"
  "67209151 67207031 a 67207449 s a s 0 134320773 r 67210157 s 67208405 s 67210199 67208339 s 67206481 s a 67208483 67206517 s 67206761 a 67204551 67202613 a s a 67206219 67202847"
  "s 67201995 a s a"
private theorem band68HighPart81_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart81 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart82 : Tree := centroidTree%
  "67205035 67203305 a 67201957 s 67197735 s 67201571 67199833 a 67198099 s 67193451 s a 67199301 67194221 s 67195841 67190327 s a 0 0 a s a"
private theorem band68HighPart82_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart82 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart80 : Tree := .split .a band68HighPart81 band68HighPart82
private theorem band68HighPart80_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart80 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart81_ok,band68HighPart82_ok⟩

private def band68HighPart83 : Tree := centroidTree%
  "0 0 a 134324719 0 0 a 0 a s r 0 0 a a"
private theorem band68HighPart83_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart83 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68HighPart79 : Tree := .split .s band68HighPart80 band68HighPart83
private theorem band68HighPart79_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart79 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart80_ok,band68HighPart83_ok⟩

private def band68HighPart77 : Tree := .split .s band68HighPart78 band68HighPart79
private theorem band68HighPart77_ok : accepts sharedFloor WideLog.register (1) band68High band68HighPart77 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart78_ok,band68HighPart79_ok⟩

def band68HighTree : Tree := .split .a band68HighPart0 band68HighPart77
private theorem band68HighTree_ok : accepts sharedFloor WideLog.register (1) band68High band68HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68HighPart0_ok,band68HighPart77_ok⟩

theorem band68High_checked : check sharedFloor WideLog.register (1) band68High band68HighTree band68Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band68HighTree_ok⟩

def band68Low : Band := ⟨67,70,20916/10000,42166/10000⟩

private def band68LowPart1 : Tree := centroidTree%
  "101873"
private theorem band68LowPart1_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart4 : Tree := centroidTree%
  "2 110485 118057 114381 118057 116245 118057 117157 1 117609 134335785 s r 1 134335337 134335785 s r a s 117157 117609 134335785 s 95165 r 134335337 134335785 s 95955 r a"
  "s r a s a s a s a"
private theorem band68LowPart4_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart8 : Tree := centroidTree%
  "2"
private theorem band68LowPart8_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart8 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart10 : Tree := centroidTree%
  "2"
private theorem band68LowPart10_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart12 : Tree := centroidTree%
  "2"
private theorem band68LowPart12_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart14 : Tree := centroidTree%
  "2"
private theorem band68LowPart14_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart17 : Tree := centroidTree%
  "2"
private theorem band68LowPart17_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart17 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart19 : Tree := centroidTree%
  "124049"
private theorem band68LowPart19_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart19 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart21 : Tree := centroidTree%
  "6"
private theorem band68LowPart21_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart21 ⟨⟨49/128,105/256⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart23 : Tree := centroidTree%
  "124457 6 1 124661 6 124763 1 134342591 134342591 a r s a s 124559 1 124661 134342389 a r s 1 134342491 134342491 a r 134342591 s s 1 124559 134342287"
  "a r 134342389 s 134342591 s a a r r s"
private theorem band68LowPart23_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart23 ⟨⟨105/256,7/16⟩,⟨0,1/4⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart25 : Tree := centroidTree%
  "124457"
private theorem band68LowPart25_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart25 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart27 : Tree := centroidTree%
  "124661 6 124763 134342591 134342591 a 134342591 134342591 a r s 124763 134342591 134342591 a 134342591 134342591 a r s r 124763 134342591 134342591 a 134342591 134342591 a r s 134342591 r"
  "r a s"
private theorem band68LowPart27_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart27 ⟨⟨105/256,217/512⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart29 : Tree := centroidTree%
  "124559 124661 134342389 a 124661 134342389 a r s 124559 124661 134342389 a 124661 134342389 a r s r 134342491 134342491 a 134342491 134342491 a r 134342591 s 134342491 134342491 a 134342491"
  "134342491 a r 134342591 s r s 124559 124661 134342389 a 124661 134342389 a r s 134342389 r 134342491 134342491 a 134342491 134342491 a r 134342591 s 134342591 r s r"
private theorem band68LowPart29_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart29 ⟨⟨217/512,441/1024⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart30 : Tree := centroidTree%
  "124559 134342287 a 124559 134342287 a r 134342389 s 124559 134342287 a 124559 134342287 a r 134342389 s r 134342591 s 124559 134342287 a 124559 134342287 a r 134342389 s 134342389 r"
  "134342591 s r"
private theorem band68LowPart30_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart30 ⟨⟨441/1024,7/16⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart28 : Tree := .split .a band68LowPart29 band68LowPart30
private theorem band68LowPart28_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart28 ⟨⟨217/512,7/16⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart29_ok,band68LowPart30_ok⟩

private def band68LowPart26 : Tree := .split .a band68LowPart27 band68LowPart28
private theorem band68LowPart26_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart26 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart27_ok,band68LowPart28_ok⟩

private def band68LowPart24 : Tree := .split .s band68LowPart25 band68LowPart26
private theorem band68LowPart24_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart24 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart25_ok,band68LowPart26_ok⟩

private def band68LowPart22 : Tree := .split .r band68LowPart23 band68LowPart24
private theorem band68LowPart22_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart22 ⟨⟨105/256,7/16⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart23_ok,band68LowPart24_ok⟩

private def band68LowPart20 : Tree := .split .a band68LowPart21 band68LowPart22
private theorem band68LowPart20_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart20 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart21_ok,band68LowPart22_ok⟩

private def band68LowPart18 : Tree := .split .s band68LowPart19 band68LowPart20
private theorem band68LowPart18_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart18 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart19_ok,band68LowPart20_ok⟩

private def band68LowPart16 : Tree := .split .a band68LowPart17 band68LowPart18
private theorem band68LowPart16_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart16 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart17_ok,band68LowPart18_ok⟩

private def band68LowPart31 : Tree := centroidTree%
  "134342591"
private theorem band68LowPart31_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart31 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart15 : Tree := .split .r band68LowPart16 band68LowPart31
private theorem band68LowPart15_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart15 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart16_ok,band68LowPart31_ok⟩

private def band68LowPart13 : Tree := .split .s band68LowPart14 band68LowPart15
private theorem band68LowPart13_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart14_ok,band68LowPart15_ok⟩

private def band68LowPart11 : Tree := .split .a band68LowPart12 band68LowPart13
private theorem band68LowPart11_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart12_ok,band68LowPart13_ok⟩

private def band68LowPart9 : Tree := .split .s band68LowPart10 band68LowPart11
private theorem band68LowPart9_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart9 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart10_ok,band68LowPart11_ok⟩

private def band68LowPart7 : Tree := .split .a band68LowPart8 band68LowPart9
private theorem band68LowPart7_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart8_ok,band68LowPart9_ok⟩

private def band68LowPart33 : Tree := centroidTree%
  "2"
private theorem band68LowPart33_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart33 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart36 : Tree := centroidTree%
  "2"
private theorem band68LowPart36_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart36 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart40 : Tree := centroidTree%
  "2 2 2 2 2 6 6 1 6 1 6 134343973 a r s r s r 6 6 6 134343973 a 6 134343973 a r s 6 6 134343973 a"
  "6 134343973 a r s r s 6 6 6 134343973 a 134344059 r s 125401 r s r r a a s a s"
private theorem band68LowPart40_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart40 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart43 : Tree := centroidTree%
  "6"
private theorem band68LowPart43_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart43 ⟨⟨49/128,7/16⟩,⟨0,1/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart46 : Tree := centroidTree%
  "6 1 6 6 6 1 6 134342995 a r s a s 6 1 6 134343297 a r 1 134343397 134343397 a r s s 1 134343097 134343097 a r 1"
  "134343197 134343197 a r s 1 134343297 134343297 a r 134343397 s s a s r a"
private theorem band68LowPart46_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart46 ⟨⟨49/128,105/256⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart47 : Tree := centroidTree%
  "1 1 6 134342693 a 134342795 134342795 a s 134342895 134342895 a 134342995 134342995 a s s 134342693 134342693 a 134342795 134342795 a s 134342995 s a 134342795 1 a 134342995 1"
  "a s a 134343097 134343197 s 134343397 s 134343359 a 1 a s r r"
private theorem band68LowPart47_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart47 ⟨⟨105/256,7/16⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart45 : Tree := .split .a band68LowPart46 band68LowPart47
private theorem band68LowPart45_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart45 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart46_ok,band68LowPart47_ok⟩

private def band68LowPart48 : Tree := centroidTree%
  "1 6 6 1 6 134343597 a r s 1 134343697 134343697 a r 134343797 s s a 1 134343497 134343497 a r 134343597 s 134343703 s 134343589 a a 1 6"
  "134343867 a r 1 134343925 134343857 a r s 134343933 s 134343819 134343797 s a 134343681 134343543 a 134343659 1 a s a s 134343451 1 a 1 s 1 s 1"
  "a a r"
private theorem band68LowPart48_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart48 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart44 : Tree := .split .s band68LowPart45 band68LowPart48
private theorem band68LowPart44_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart44 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart45_ok,band68LowPart48_ok⟩

private def band68LowPart42 : Tree := .split .r band68LowPart43 band68LowPart44
private theorem band68LowPart42_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart42 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart43_ok,band68LowPart44_ok⟩

private def band68LowPart52 : Tree := centroidTree%
  "2 6 6 6 6 134342995 a 6 134342995 a r s 6 6 134342995 a 6 134342995 a r s r 6 6 134342995 a 6 134342995 a r s 134342995"
  "r r a s a"
private theorem band68LowPart52_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart52 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart55 : Tree := centroidTree%
  "6"
private theorem band68LowPart55_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart55 ⟨⟨49/128,203/512⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart57 : Tree := centroidTree%
  "6 6 134343297 a 6 134343297 a r 134343397 134343397 a 134343397 134343397 a r s 6 134343297 a 6 134343297 a r 134343397 134343397 a 134343397 134343397 a r s r"
  "s"
private theorem band68LowPart57_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart57 ⟨⟨203/512,413/1024⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart58 : Tree := centroidTree%
  "134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s 134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197 a r s r 134343297"
  "134343297 a 134343297 134343297 a r 134343397 s 134343297 134343297 a 134343297 134343297 a r 134343397 s r s"
private theorem band68LowPart58_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart58 ⟨⟨413/1024,105/256⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart56 : Tree := .split .a band68LowPart57 band68LowPart58
private theorem band68LowPart56_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart56 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart57_ok,band68LowPart58_ok⟩

private def band68LowPart54 : Tree := .split .a band68LowPart55 band68LowPart56
private theorem band68LowPart54_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart54 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart55_ok,band68LowPart56_ok⟩

private def band68LowPart59 : Tree := centroidTree%
  "6 6 6 134343297 a 6 134343297 a r 134343397 134343397 a 134343397 134343397 a r s 134343397 r s 134343097 134343097 a 134343097 134343097 a r 134343197 134343197 a 134343197 134343197"
  "a r s 134343197 r 134343297 134343297 a 134343297 134343297 a r 134343397 s 134343397 r s a a"
private theorem band68LowPart59_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart59 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart53 : Tree := .split .r band68LowPart54 band68LowPart59
private theorem band68LowPart53_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart53 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart54_ok,band68LowPart59_ok⟩

private def band68LowPart51 : Tree := .split .s band68LowPart52 band68LowPart53
private theorem band68LowPart51_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart51 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart52_ok,band68LowPart53_ok⟩

private def band68LowPart64 : Tree := centroidTree%
  "6 134342693 a 6 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 6 134342693 a 6 134342693 a r 134342795 134342795 a 134342795 134342795 a r s r 134342895"
  "134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s r s"
private theorem band68LowPart64_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart64 ⟨⟨105/256,427/1024⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart65 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s r 134342995"
  "s"
private theorem band68LowPart65_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart65 ⟨⟨427/1024,217/512⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart63 : Tree := .split .a band68LowPart64 band68LowPart65
private theorem band68LowPart63_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart63 ⟨⟨105/256,217/512⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart64_ok,band68LowPart65_ok⟩

private def band68LowPart66 : Tree := centroidTree%
  "134342795 134342795 a 134342795 134342795 a r 134342995 134342995 a 134342995 134342995 a r s"
private theorem band68LowPart66_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart66 ⟨⟨217/512,7/16⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart62 : Tree := .split .a band68LowPart63 band68LowPart66
private theorem band68LowPart62_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart62 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart63_ok,band68LowPart66_ok⟩

private def band68LowPart67 : Tree := centroidTree%
  "134343097 134343197 s 134343097 134343197 s r 134343397 s 134343359 a 134343197 134343081 a 134343197 134343081 a r 134343195 134343055 a 134343195 134343055 a r s a"
private theorem band68LowPart67_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart67 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart61 : Tree := .split .s band68LowPart62 band68LowPart67
private theorem band68LowPart61_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart61 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart62_ok,band68LowPart67_ok⟩

private def band68LowPart69 : Tree := centroidTree%
  "6 134342693 a 6 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 134342795 r 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s"
  "134342995 r s 134342693 134342693 a 134342693 134342693 a r 134342795 134342795 a 134342795 134342795 a r s 134342795 r 134342995 s a 134342795 134342795 a 134342795 r 134342995 134342995 a 134342995"
  "r s a"
private theorem band68LowPart69_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart69 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart70 : Tree := centroidTree%
  "134343097 134343197 s 134343197 r 134343397 s 134343359 a 134343197 134343081 a 134343197 r 134343195 134343055 a 134343237 r s a"
private theorem band68LowPart70_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart70 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart68 : Tree := .split .s band68LowPart69 band68LowPart70
private theorem band68LowPart68_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart68 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart69_ok,band68LowPart70_ok⟩

private def band68LowPart60 : Tree := .split .r band68LowPart61 band68LowPart68
private theorem band68LowPart60_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart60 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart61_ok,band68LowPart68_ok⟩

private def band68LowPart50 : Tree := .split .a band68LowPart51 band68LowPart60
private theorem band68LowPart50_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart50 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart51_ok,band68LowPart60_ok⟩

private def band68LowPart74 : Tree := centroidTree%
  "6 6 6 134343597 a 6 134343597 a r s 6 6 134343597 a 6 134343597 a r s r 134343697 134343697 a 134343697 134343697 a r 134343797 s 134343697 134343697 a"
  "134343697 134343697 a r 134343797 s r s a 134343497 134343497 a 134343497 134343497 a r 134343597 s 134343497 134343497 a 134343497 134343497 a r 134343597 s r 134343703 s 134343589 a"
  "a"
private theorem band68LowPart74_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart74 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart75 : Tree := centroidTree%
  "6 134343867 a 6 134343867 a r 134343925 134343857 a 134343925 134343857 a r s 6 134343867 a 6 134343867 a r 134343925 134343857 a 134343925 134343857 a r s r 134343933"
  "s 134343819 134343797 s a 134343681 134343543 a 134343681 134343543 a r 134343659 134343519 a 134343659 134343519 a r s a"
private theorem band68LowPart75_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart75 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart73 : Tree := .split .s band68LowPart74 band68LowPart75
private theorem band68LowPart73_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart73 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart74_ok,band68LowPart75_ok⟩

private def band68LowPart76 : Tree := centroidTree%
  "134343451 134343311 a 134343451 134343311 a r 134343427 134343287 a 134343427 134343287 a r s 134343403 134343263 a 134343403 134343263 a r 134343419 s s 134343171 134343031 a 134343171 134343031 a r"
  "134343187 s 134343163 s a"
private theorem band68LowPart76_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart76 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart72 : Tree := .split .a band68LowPart73 band68LowPart76
private theorem band68LowPart72_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart72 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart73_ok,band68LowPart76_ok⟩

private def band68LowPart78 : Tree := centroidTree%
  "6 6 6 134343597 a 134343597 r s 134343597 r 134343697 134343697 a 134343697 r 134343797 s 134343713 r s a 134343497 134343497 a 134343497 r 134343597 s 134343597 r 134343703 s"
  "134343589 a a 6 134343867 a 134343897 r 134343925 134343857 a 134343945 r s 134343429 r 134343933 s 134343819 134343797 s a 134343681 134343543 a 134343429 r 134343659 134343519 a 134343129 r"
  "s a s"
private theorem band68LowPart78_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart78 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart79 : Tree := centroidTree%
  "134343451 134343311 a 134343489 r 134343427 134343287 a 134343467 r s 134343403 134343263 a 134343429 r 134343419 s s 134343171 134343031 a 134343213 r 134343187 s 134343163 s a"
private theorem band68LowPart79_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart79 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart77 : Tree := .split .a band68LowPart78 band68LowPart79
private theorem band68LowPart77_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart77 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart78_ok,band68LowPart79_ok⟩

private def band68LowPart71 : Tree := .split .r band68LowPart72 band68LowPart77
private theorem band68LowPart71_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart71 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart72_ok,band68LowPart77_ok⟩

private def band68LowPart49 : Tree := .split .s band68LowPart50 band68LowPart71
private theorem band68LowPart49_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart49 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart50_ok,band68LowPart71_ok⟩

private def band68LowPart41 : Tree := .split .r band68LowPart42 band68LowPart49
private theorem band68LowPart41_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart41 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart42_ok,band68LowPart49_ok⟩

private def band68LowPart39 : Tree := .split .a band68LowPart40 band68LowPart41
private theorem band68LowPart39_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart39 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart40_ok,band68LowPart41_ok⟩

private def band68LowPart80 : Tree := centroidTree%
  "123411"
private theorem band68LowPart80_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart80 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart38 : Tree := .split .r band68LowPart39 band68LowPart80
private theorem band68LowPart38_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart38 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart39_ok,band68LowPart80_ok⟩

private def band68LowPart85 : Tree := centroidTree%
  "2 6 1 6 6 1 6 134344079 a r 134344155 s s 134344049 134344039 s 134344029 s a a 6 6 134344271 s 134344261 s a 134344145 134344009 a 134344125 134343987"
  "a s a s r r a"
private theorem band68LowPart85_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart85 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart87 : Tree := centroidTree%
  "2"
private theorem band68LowPart87_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart87 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart89 : Tree := centroidTree%
  "6 6 6 134344079 a 6 134344079 a r 134344155 s 6 134344079 a 6 134344079 a r 134344155 s r s 134344049 134344039 s 134344049 134344039 s r 134344029 s a"
  "a 6 6 6 134344079 a 134344165 r 134344155 s 124815 r s 134344049 134344039 s 125117 r 134344029 s a a r"
private theorem band68LowPart89_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart89 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart90 : Tree := centroidTree%
  "6 6 134344271 s 6 134344271 s r 134344261 s 134344281 r a 134344145 134344009 a 134344145 134344009 a r 134344125 134343987 a 134344125 134343987 a r s 134344181 r a"
private theorem band68LowPart90_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart90 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart88 : Tree := .split .s band68LowPart89 band68LowPart90
private theorem band68LowPart88_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart88 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart89_ok,band68LowPart90_ok⟩

private def band68LowPart86 : Tree := .split .a band68LowPart87 band68LowPart88
private theorem band68LowPart86_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart86 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart87_ok,band68LowPart88_ok⟩

private def band68LowPart84 : Tree := .split .r band68LowPart85 band68LowPart86
private theorem band68LowPart84_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart84 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart85_ok,band68LowPart86_ok⟩

private def band68LowPart92 : Tree := centroidTree%
  "6 2 2 134344611 s 6 134344493 s 134344475 s a a 1 134344377 134344241 a r 1 134344359 134344223 a r s 1 134344339 134344203 a r 1 134344321 134344183 a"
  "r s s 1 134344105 134343967 a r 1 134344085 1 a r s 134344101 1 s s a a r"
private theorem band68LowPart92_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart92 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart94 : Tree := centroidTree%
  "2 6 2 134344493 a 2 134344493 a r s a 2 6 134344475 a 6 134344475 a r 134344593 134344457 a 134344593 134344457 a r s a s 134345003 r"
private theorem band68LowPart94_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart94 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart95 : Tree := centroidTree%
  "134344377 134344241 a 134344377 134344241 a r 134344359 134344223 a 134344359 134344223 a r s 134344413 r 134344339 134344203 a 134344339 134344203 a r 134344321 134344183 a 134344321 134344183 a r s"
  "134344375 r s 134344105 134343967 a 134344105 134343967 a r 134344085 134343947 a 134344085 134343947 a r s 134344141 r 134344101 134344083 s 134344101 r s a"
private theorem band68LowPart95_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart95 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart93 : Tree := .split .a band68LowPart94 band68LowPart95
private theorem band68LowPart93_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart93 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart94_ok,band68LowPart95_ok⟩

private def band68LowPart91 : Tree := .split .r band68LowPart92 band68LowPart93
private theorem band68LowPart91_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart91 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart92_ok,band68LowPart93_ok⟩

private def band68LowPart83 : Tree := .split .s band68LowPart84 band68LowPart91
private theorem band68LowPart83_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart83 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart84_ok,band68LowPart91_ok⟩

private def band68LowPart97 : Tree := centroidTree%
  "6 1 134343913 134343775 a r 1 134343891 134343753 a r s 1 134343871 1 a r 1 1 1 a r s s 1 a r 1 a 1 1 a"
  "s"
private theorem band68LowPart97_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart97 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart99 : Tree := centroidTree%
  "134343913 134343775 a 134343913 134343775 a r 134343891 134343753 a 134343891 134343753 a r s 134343871 134343731 a 134343871 134343731 a r 134343849 134343709 a 134343849 134343709 a r s s 134343637"
  "134343497 a 134343637 134343497 a r 134343653 s 134343631 s a 134343397 134343115 a 134343349 134343065 a s a 134343865 134343587 a 134343825 134343543 a s 134343303 134343015 a 134343257 134342967 a"
  "s a s"
private theorem band68LowPart99_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart99 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart100 : Tree := centroidTree%
  "134343913 134343775 a 134343891 134343753 a s 134343907 134343887 s s 134343637 134343497 a 134343653 s 134343631 s a 134343397 134343115 a 134343349 134343065 a s a 134342845 r 134343941 134343383 a"
  "s"
private theorem band68LowPart100_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart100 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart98 : Tree := .split .r band68LowPart99 band68LowPart100
private theorem band68LowPart98_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart98 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart99_ok,band68LowPart100_ok⟩

private def band68LowPart96 : Tree := .split .r band68LowPart97 band68LowPart98
private theorem band68LowPart96_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart96 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart97_ok,band68LowPart98_ok⟩

private def band68LowPart82 : Tree := .split .a band68LowPart83 band68LowPart96
private theorem band68LowPart82_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart82 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart83_ok,band68LowPart96_ok⟩

private def band68LowPart101 : Tree := centroidTree%
  "121027"
private theorem band68LowPart101_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart101 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart81 : Tree := .split .r band68LowPart82 band68LowPart101
private theorem band68LowPart81_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart81 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart82_ok,band68LowPart101_ok⟩

private def band68LowPart37 : Tree := .split .s band68LowPart38 band68LowPart81
private theorem band68LowPart37_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart37 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart38_ok,band68LowPart81_ok⟩

private def band68LowPart35 : Tree := .split .a band68LowPart36 band68LowPart37
private theorem band68LowPart35_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart35 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart36_ok,band68LowPart37_ok⟩

private def band68LowPart104 : Tree := centroidTree%
  "2 2 2 782653 a 2 782653 a r s 0 r s"
private theorem band68LowPart104_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart104 ⟨⟨7/32,35/128⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart108 : Tree := centroidTree%
  "2 2 2 6 2 1 2 134344927 a r s r 2 2 134344927 a 2 134344927 a r s 125669 r r a s a"
private theorem band68LowPart108_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart108 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart110 : Tree := centroidTree%
  "2 2 6 1 2 2092807 a r 1 1830593 2092833 a r s r s 6 1 136703965 134344911 a r 1 136703991 134344895 a r s r 6 1 136704017"
  "134344879 a r 134345029 s r s a a"
private theorem band68LowPart110_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart110 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart111 : Tree := centroidTree%
  "2 2 2 2092807 a 136310827 r 1830593 2092833 a 136310851 r s 124495 r s 136703965 134344911 a 134345075 r 136703991 134344895 a 134345059 r s 125083 r 136704017 134344879 a"
  "134345045 r 134345029 s 124495 r s a a"
private theorem band68LowPart111_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart111 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart109 : Tree := .split .r band68LowPart110 band68LowPart111
private theorem band68LowPart109_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart109 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart110_ok,band68LowPart111_ok⟩

private def band68LowPart107 : Tree := .split .s band68LowPart108 band68LowPart109
private theorem band68LowPart107_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart107 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart108_ok,band68LowPart109_ok⟩

private def band68LowPart112 : Tree := centroidTree%
  "118575"
private theorem band68LowPart112_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart112 ⟨⟨35/128,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart106 : Tree := .split .r band68LowPart107 band68LowPart112
private theorem band68LowPart106_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart106 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart107_ok,band68LowPart112_ok⟩

private def band68LowPart113 : Tree := centroidTree%
  "6 2 1568677 a 1044191 1568719 a s 136310899 134345013 a 136310947 134344983 a s a 1044231 1568763 a 1044271 135786535 a s 136310993 1 a 1 s a s r 2"
  "1568677 a 1044191 1568719 a s 136310899 134345013 a 136310947 134344983 a s a 135787053 136310993 134344953 a 134345219 s a s 123903 r r 116073 r"
private theorem band68LowPart113_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart113 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart105 : Tree := .split .s band68LowPart106 band68LowPart113
private theorem band68LowPart105_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart105 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart106_ok,band68LowPart113_ok⟩

private def band68LowPart103 : Tree := .split .a band68LowPart104 band68LowPart105
private theorem band68LowPart103_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart103 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart104_ok,band68LowPart105_ok⟩

private def band68LowPart117 : Tree := centroidTree%
  "6 1 2 134344709 a 6 134344693 a s 134344809 134344675 a 134344793 134344659 a s s 134344575 134344439 a 134344557 134344421 a s 134344539 134344403 a 134344557 s s a 134344303"
  "134344165 a 134344319 s 1 s 1 a a 134344777 134344641 a 134344793 s 134344777 s 134344539 a 1 a s r r 1 a"
private theorem band68LowPart117_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart117 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart121 : Tree := centroidTree%
  "2 134344709 a 2 134344709 a r 6 134344693 a 6 134344693 a r s 126251 r 134344809 134344675 a 134344809 134344675 a r 134344793 134344659 a 134344793 134344659 a r s"
  "125669 r s 134344575 134344439 a 134344575 134344439 a r 134344557 134344421 a 134344557 134344421 a r s 134343979 r 134344539 134344403 a 134344539 134344403 a r 134344557 s 125669 r s"
  "a"
private theorem band68LowPart121_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart121 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart122 : Tree := centroidTree%
  "134344303 134344165 a 134344303 134344165 a r 134344319 s 134343979 r 134344301 s 134344063 a"
private theorem band68LowPart122_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart122 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart120 : Tree := .split .a band68LowPart121 band68LowPart122
private theorem band68LowPart120_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart120 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart121_ok,band68LowPart122_ok⟩

private def band68LowPart123 : Tree := centroidTree%
  "134344777 134344641 a 134344809 r 134344793 s 125083 r 134344777 s 134344539 a 134344263 134343983 a 125083 r 134344227 134343943 a 124495 r s a"
private theorem band68LowPart123_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart123 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart119 : Tree := .split .s band68LowPart120 band68LowPart123
private theorem band68LowPart119_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart119 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart120_ok,band68LowPart123_ok⟩

private def band68LowPart124 : Tree := centroidTree%
  "134343783 134343499 a 134343857 r 134343741 134343453 a 134343397 r s 134343775 134343735 s s 134343291 134343245 s 134343199 s a"
private theorem band68LowPart124_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart124 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart118 : Tree := .split .a band68LowPart119 band68LowPart124
private theorem band68LowPart118_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart118 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart119_ok,band68LowPart124_ok⟩

private def band68LowPart116 : Tree := .split .r band68LowPart117 band68LowPart118
private theorem band68LowPart116_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart116 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart117_ok,band68LowPart118_ok⟩

private def band68LowPart125 : Tree := centroidTree%
  "118575"
private theorem band68LowPart125_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart125 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart115 : Tree := .split .r band68LowPart116 band68LowPart125
private theorem band68LowPart115_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart115 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart116_ok,band68LowPart125_ok⟩

private def band68LowPart126 : Tree := centroidTree%
  "1 134344743 134344469 a 123903 r 134344711 134344433 a 123309 r s r 1 134344745 134344713 s r s 116073 r 1 134344261 134344223 s r 134344187 s 116073 r a 1"
  "134343693 134343107 a r 1 134343611 134343015 a r s 116073 r a"
private theorem band68LowPart126_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart126 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart114 : Tree := .split .s band68LowPart115 band68LowPart126
private theorem band68LowPart114_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart114 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart115_ok,band68LowPart126_ok⟩

private def band68LowPart102 : Tree := .split .a band68LowPart103 band68LowPart114
private theorem band68LowPart102_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart102 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart103_ok,band68LowPart114_ok⟩

private def band68LowPart34 : Tree := .split .s band68LowPart35 band68LowPart102
private theorem band68LowPart34_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart34 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart35_ok,band68LowPart102_ok⟩

private def band68LowPart32 : Tree := .split .a band68LowPart33 band68LowPart34
private theorem band68LowPart32_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart32 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart33_ok,band68LowPart34_ok⟩

private def band68LowPart6 : Tree := .split .s band68LowPart7 band68LowPart32
private theorem band68LowPart6_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart7_ok,band68LowPart32_ok⟩

private def band68LowPart131 : Tree := centroidTree%
  "121543 119823 121543 120689 1 121117 134339271 134339271 a 134339271 134339271 a r s r 1 134338845 134338845 a 134338845 134338845 a r 134339271 134339271 a 134339271 134339271 a r s r"
  "a s a s a"
private theorem band68LowPart131_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart131 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart134 : Tree := centroidTree%
  "123223 122389 1 122807 123223 123015 134340951 s 123015 134340951 s r a s 122807 134340535 a 122807 134340535 a r 134340951 134340951 a 134340951 134340951 a r s a r s"
  "a"
private theorem band68LowPart134_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart134 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart137 : Tree := centroidTree%
  "6 1 123637 124049 123843 1 1 a s a s 123637 1 a 1 s a 124253 124355 134342185 s s 124253 1 s a 1 1 a 1 s s"
  "1 a 1 a s r r"
private theorem band68LowPart137_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart137 ⟨⟨7/16,63/128⟩,⟨0,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart140 : Tree := centroidTree%
  "123637 124049 123843 124049 134341777 a 124049 134341777 a r 124049 134341777 a 124049 134341777 a r r s a s"
private theorem band68LowPart140_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart140 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart142 : Tree := centroidTree%
  "123637 123843 134341571 a 123843 134341571 a r 134341777 134341777 a 134341777 134341777 a r s 123843 134341571 a 123843 134341571 a r 134341777 134341777 a 134341777 134341777 a r s r"
  "s"
private theorem band68LowPart142_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart142 ⟨⟨119/256,245/512⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart143 : Tree := centroidTree%
  "123431 123637 134341365 a 123637 134341365 a r s 123431 123637 134341365 a 123637 134341365 a r s r 134341571 134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a"
  "r s 134341571 134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a r s r s"
private theorem band68LowPart143_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart143 ⟨⟨245/512,63/128⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart141 : Tree := .split .a band68LowPart142 band68LowPart143
private theorem band68LowPart141_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart141 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart142_ok,band68LowPart143_ok⟩

private def band68LowPart139 : Tree := .split .a band68LowPart140 band68LowPart141
private theorem band68LowPart139_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart139 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart140_ok,band68LowPart141_ok⟩

private def band68LowPart146 : Tree := centroidTree%
  "124253 124355 134342185 s 124355 134342185 s r s 124253 124355 134342185 s 124355 134342185 s r s r 124253 134342185 s 124253 134342185 s r a 134341981 134341981 a 134341981 134341981"
  "a r 134342185 134342185 a 134342185 134342185 a r s 134341981 134341981 a 134341981 134341981 a r 134342185 134342185 a 134342185 134342185 a r s r a"
private theorem band68LowPart146_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart146 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart147 : Tree := centroidTree%
  "134342389 134342389 a 134342389 134342389 a r 134342591 134342591 a 134342591 134342591 a r s 134342389 134342389 a 134342389 134342389 a r 134342591 134342591 a 134342591 r s r 134342389 134342389 a"
  "134342389 134342389 a r 134342591 134342591 a 134342591 134342591 a r s 134342389 134342389 a 134342389 134342389 a r 134342591 134342591 a 134342591 r s r a"
private theorem band68LowPart147_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart147 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart145 : Tree := .split .s band68LowPart146 band68LowPart147
private theorem band68LowPart145_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart145 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart146_ok,band68LowPart147_ok⟩

private def band68LowPart148 : Tree := centroidTree%
  "134341981 134341981 a 134341981 134341981 a r 134342185 134342185 a 134342185 134342185 a r s 134341981 134341981 a 134341981 134341981 a r 134342185 134342185 a 134342185 134342185 a r s r 134342389"
  "134342501 s 134342389 134342501 s r s 134341981 134342185 s 134341981 134342185 s r 134342247 s a"
private theorem band68LowPart148_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart148 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart144 : Tree := .split .a band68LowPart145 band68LowPart148
private theorem band68LowPart144_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart144 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart145_ok,band68LowPart148_ok⟩

private def band68LowPart138 : Tree := .split .s band68LowPart139 band68LowPart144
private theorem band68LowPart138_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart138 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart139_ok,band68LowPart144_ok⟩

private def band68LowPart136 : Tree := .split .r band68LowPart137 band68LowPart138
private theorem band68LowPart136_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart136 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart137_ok,band68LowPart138_ok⟩

private def band68LowPart150 : Tree := centroidTree%
  "1 134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s 134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s r"
  "134341777 s r 1 134341365 134341777 s r a 1 134341365 134341295 a 134341365 134341295 a r 134341515 134341225 a 134341515 134341225 a r s r a"
private theorem band68LowPart150_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart150 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart151 : Tree := centroidTree%
  "1 134342023 134341737 a 134342023 134341737 a r 134341961 134341671 a 134341961 134341671 a r s r 1 134341447 134341157 a 134341447 134341157 a r 134341381 134341087 a 134341381 134341087 a r"
  "s r a"
private theorem band68LowPart151_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart151 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart149 : Tree := .split .s band68LowPart150 band68LowPart151
private theorem band68LowPart149_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart149 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart150_ok,band68LowPart151_ok⟩

private def band68LowPart135 : Tree := .split .a band68LowPart136 band68LowPart149
private theorem band68LowPart135_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart135 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart136_ok,band68LowPart149_ok⟩

private def band68LowPart133 : Tree := .split .s band68LowPart134 band68LowPart135
private theorem band68LowPart133_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart133 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart134_ok,band68LowPart135_ok⟩

private def band68LowPart154 : Tree := centroidTree%
  "121967 1 134340117 134340117 a 134340117 134340117 a r r s 1 134339695 134339695 a 134339695 134339695 a r 134340117 134340117 a 134340117 134340117 a r s r a 1 134340535 134340535"
  "a 134340535 134340535 a r 134340951 134340791 a 134340951 134340791 a r s r 1 134340535 134340291 a 134340535 134340291 a r 134340501 134340209 a 134340501 134340209 a r s r a"
  "s"
private theorem band68LowPart154_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart154 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart155 : Tree := centroidTree%
  "1 134341007 134340717 a 134341007 134340717 a r 134340935 134340641 a 134340935 134340641 a r s r 1 134340965 134340893 s r s 1 134340529 134340451 s r 134340375 s a"
private theorem band68LowPart155_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart155 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart153 : Tree := .split .s band68LowPart154 band68LowPart155
private theorem band68LowPart153_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart153 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart154_ok,band68LowPart155_ok⟩

private def band68LowPart156 : Tree := centroidTree%
  "1 134339695 134339695 a 134339695 134339695 a r 134340081 134339791 a 134340081 134339791 a r s r 1 134340105 134340023 s r s 1 134339587 134339297 a 134339587 134339297 a r 134339609"
  "s r 134339521 s a 1 134339941 134339347 a r 1 134339777 134339171 a r s s"
private theorem band68LowPart156_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart156 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart152 : Tree := .split .a band68LowPart153 band68LowPart156
private theorem band68LowPart152_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart152 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart153_ok,band68LowPart156_ok⟩

private def band68LowPart132 : Tree := .split .a band68LowPart133 band68LowPart152
private theorem band68LowPart132_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart132 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart133_ok,band68LowPart152_ok⟩

private def band68LowPart130 : Tree := .split .s band68LowPart131 band68LowPart132
private theorem band68LowPart130_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart130 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart131_ok,band68LowPart132_ok⟩

private def band68LowPart160 : Tree := centroidTree%
  "119823 1 120257 134338417 134338417 a 134338417 134338417 a r s r 1 134338845 134338845 a 134338845 134338845 a r 134339209 s r s 1 134337985 134337985 a 134337985 134337985 a r"
  "134338417 134338417 a 134338417 134338417 a r s r 1 134338727 134338629 s r s a s"
private theorem band68LowPart160_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart160 ⟨⟨21/32,91/128⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart161 : Tree := centroidTree%
  "118945 1 119385 134337551 134337551 a 134337551 134337551 a r s r 1 134337113 134337113 a 134337113 134337113 a r 134337551 s r a s 1 134337985 134338251 s r 134338145 s"
  "134337779 134337559 s a s"
private theorem band68LowPart161_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart161 ⟨⟨91/128,49/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart159 : Tree := .split .a band68LowPart160 band68LowPart161
private theorem band68LowPart159_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart159 ⟨⟨21/32,49/64⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart160_ok,band68LowPart161_ok⟩

private def band68LowPart162 : Tree := centroidTree%
  "1 118503 134336673 134336673 a 134336673 134336673 a r s r 1 134337113 134337315 s r s 1 134336231 134336673 s r 134336855 s a 1 134337197 134336611 a r 1 134336965"
  "134336369 a r s s 1 134336533 134335961 a r 1 134336277 134335693 a r s 1 134336021 134335427 a r 1 134335765 134335159 a r s s a"
private theorem band68LowPart162_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart162 ⟨⟨49/64,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart158 : Tree := .split .a band68LowPart159 band68LowPart162
private theorem band68LowPart158_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart158 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart159_ok,band68LowPart162_ok⟩

private def band68LowPart163 : Tree := centroidTree%
  "1 134339117 134338529 a r 1 134338931 134338333 a r s 1 134338743 134338135 a r 1 134338557 134337937 a r s s 1 134337937 134337339 a r 1 134337727 134337117 a"
  "r s 134337763 134337559 s s a 1 134336733 134336125 a r 134336757 s 134336529 s 134335775 134335523 s 134335273 s a a"
private theorem band68LowPart163_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart163 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart157 : Tree := .split .s band68LowPart158 band68LowPart163
private theorem band68LowPart157_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart157 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart158_ok,band68LowPart163_ok⟩

private def band68LowPart129 : Tree := .split .a band68LowPart130 band68LowPart157
private theorem band68LowPart129_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart129 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart130_ok,band68LowPart157_ok⟩

private def band68LowPart170 : Tree := centroidTree%
  "1 134342795 134342795 a 134342795 134342795 a r 134342967 134342825 a 134342967 134342825 a r s 134342795 134342795 a 134342795 r 134342967 134342825 a 134342995 r s r 134342941 134342799 a 134342941"
  "134342799 a r 134342957 s 134342941 134342799 a 134342983 r 134342957 s r s r 1 134342755 134342727 s 134342755 134342727 s r 134342701 s r a 1 134342473 134342187 a 134342473"
  "134342187 a r 134342417 134342127 a 134342417 134342127 a r s r a"
private theorem band68LowPart170_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart170 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart171 : Tree := centroidTree%
  "1 134342931 134342647 a 134342931 134342647 a r 134342879 134342593 a 134342879 134342593 a r s r 1 134342359 134342069 a 134342359 134342069 a r 134342303 134342009 a 134342303 134342009 a r"
  "s r a"
private theorem band68LowPart171_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart171 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart169 : Tree := .split .s band68LowPart170 band68LowPart171
private theorem band68LowPart169_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart169 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart170_ok,band68LowPart171_ok⟩

private def band68LowPart172 : Tree := centroidTree%
  "1 134342829 134342539 a 134342829 134342539 a r 134342777 134342485 a 134342777 134342485 a r s r 1 134342811 134342761 s r s 1 134342337 134342281 s r 134342225 s a"
private theorem band68LowPart172_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart172 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart168 : Tree := .split .s band68LowPart169 band68LowPart172
private theorem band68LowPart168_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart168 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart169_ok,band68LowPart172_ok⟩

private def band68LowPart173 : Tree := centroidTree%
  "1 134341899 134341607 a 134341899 134341607 a r 134341837 134341543 a 134341837 134341543 a r s r 1 134341869 134341809 s r s 1 134341411 134341345 s r 134341279 s a 1"
  "134341749 134341147 a r 1 134341627 134341015 a r s s"
private theorem band68LowPart173_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart173 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart167 : Tree := .split .a band68LowPart168 band68LowPart173
private theorem band68LowPart167_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart167 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart168_ok,band68LowPart173_ok⟩

private def band68LowPart174 : Tree := centroidTree%
  "1 134340821 134340221 a r 1 134340679 134340069 a r s 1 134340537 134339915 a r 134340603 s s 1 134339613 134338997 a r 1 134339449 134338821 a r s 134339509 s"
  "a"
private theorem band68LowPart174_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart174 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart166 : Tree := .split .a band68LowPart167 band68LowPart174
private theorem band68LowPart166_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart166 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart167_ok,band68LowPart174_ok⟩

private def band68LowPart175 : Tree := centroidTree%
  "1 134342709 134342113 a r 1 134342609 134342003 a r s 1 134342507 134341891 a r 134342581 s s 1 134341505 134340883 a r 134341577 s 134341459 s a 134340463 134339189 a"
  "134340185 134338869 a s a"
private theorem band68LowPart175_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart175 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart165 : Tree := .split .s band68LowPart166 band68LowPart175
private theorem band68LowPart165_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart165 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart166_ok,band68LowPart175_ok⟩

private def band68LowPart176 : Tree := centroidTree%
  "134338607 134338425 s 134338243 s 134337353 134336945 s a 134336075 117045 a 117891 116543 a s a 134337879 118807 a 134337515 118399 a s 117437 1 a 0 s a s"
private theorem band68LowPart176_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart176 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart164 : Tree := .split .a band68LowPart165 band68LowPart176
private theorem band68LowPart164_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart164 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart165_ok,band68LowPart176_ok⟩

private def band68LowPart128 : Tree := .split .s band68LowPart129 band68LowPart164
private theorem band68LowPart128_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart128 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart129_ok,band68LowPart164_ok⟩

private def band68LowPart179 : Tree := centroidTree%
  "121543 119823 121543 120689 121117 134339271 134339271 a 118893 r s 134338845 134338845 a 119509 r 134339271 134339271 a 118893 r s a s a s a 123223 122389 134340951 s a"
  "121967 134339695 134339695 a a 134339695 134339695 a 134339587 134339297 a a a 134339695 r 134340117 134340117 a s 134340951 s a 118275 r 134342591 134341653 a s s 110483 r"
private theorem band68LowPart179_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart179 ⟨⟨7/16,21/32⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart183 : Tree := centroidTree%
  "119823 118945 119385 134337551 134337551 a 134337551 r s 134337113 134337113 a 134337113 r 134337551 s a s a 120257 134338417 134338417 a s 134338845 134338845 a 134339209 s s 134337985 134337985"
  "a 134338417 134338417 a s 134338727 134338629 s s a 134337985 134338251 s 134338145 s 134337779 134337559 s a a 134338459 r s"
private theorem band68LowPart183_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart183 ⟨⟨21/32,49/64⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart184 : Tree := centroidTree%
  "118503 134336673 134336673 a 134336673 r s 134337113 134337315 s s 134336231 134336673 s 134336855 s a 134336533 134335961 a 134336277 134335693 a s a 134337197 134336611 a 134336965 134336369 a s"
  "134336021 134335427 a 134335765 134335159 a s a s"
private theorem band68LowPart184_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart184 ⟨⟨49/64,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart182 : Tree := .split .a band68LowPart183 band68LowPart184
private theorem band68LowPart182_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart182 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart183_ok,band68LowPart184_ok⟩

private def band68LowPart185 : Tree := centroidTree%
  "134339117 134338529 a 134339153 s 134338171 a 134339397 s 134336983 134335775 a 134337017 s a"
private theorem band68LowPart185_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart185 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart181 : Tree := .split .s band68LowPart182 band68LowPart185
private theorem band68LowPart181_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart181 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart182_ok,band68LowPart185_ok⟩

private def band68LowPart186 : Tree := centroidTree%
  "110483"
private theorem band68LowPart186_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart186 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart180 : Tree := .split .r band68LowPart181 band68LowPart186
private theorem band68LowPart180_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart180 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart181_ok,band68LowPart186_ok⟩

private def band68LowPart178 : Tree := .split .a band68LowPart179 band68LowPart180
private theorem band68LowPart178_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart178 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart179_ok,band68LowPart180_ok⟩

private def band68LowPart187 : Tree := centroidTree%
  "134341139 134339823 a"
private theorem band68LowPart187_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart187 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart177 : Tree := .split .s band68LowPart178 band68LowPart187
private theorem band68LowPart177_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart177 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart178_ok,band68LowPart187_ok⟩

private def band68LowPart127 : Tree := .split .r band68LowPart128 band68LowPart177
private theorem band68LowPart127_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart127 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart128_ok,band68LowPart177_ok⟩

private def band68LowPart5 : Tree := .split .a band68LowPart6 band68LowPart127
private theorem band68LowPart5_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart6_ok,band68LowPart127_ok⟩

private def band68LowPart3 : Tree := .split .s band68LowPart4 band68LowPart5
private theorem band68LowPart3_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart4_ok,band68LowPart5_ok⟩

private def band68LowPart191 : Tree := centroidTree%
  "67219349"
private theorem band68LowPart191_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart191 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart194 : Tree := centroidTree%
  "67223245"
private theorem band68LowPart194_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart194 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart196 : Tree := centroidTree%
  "116245 1 116703 134334885 s r 134335665 s 134334885 134335099 s a s 115319 1 67225109 134333973 a r s 1 134334833 134334271 a r 1 134334529 134333955 a r s s"
  "a 67224183 1 134333973 134333481 a r s 1 134333707 134333141 a r 1 134333379 134332799 a r s s 1 134333047 134332729 a r 1 134332923 134332363 a r s 1"
  "134332571 67223135 a r 0 67223353 67222769 a r s s a a"
private theorem band68LowPart196_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart196 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart197 : Tree := centroidTree%
  "116245 115319 67225109 134333973 a s a 116703 134334885 s 134335665 s 134334885 134335099 s a 134334833 134334271 a 134334529 134333955 a s a s 99305 r 67224183 134333973 134333481 a s"
  "134333047 134332729 a 134332923 134332363 a s a 134333707 134333141 a 134333379 134332799 a s 134332571 67223135 a 67223353 67222769 a s a s 102935 r a"
private theorem band68LowPart197_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart197 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart195 : Tree := .split .r band68LowPart196 band68LowPart197
private theorem band68LowPart195_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart195 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart196_ok,band68LowPart197_ok⟩

private def band68LowPart193 : Tree := .split .s band68LowPart194 band68LowPart195
private theorem band68LowPart193_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart193 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart194_ok,band68LowPart195_ok⟩

private def band68LowPart199 : Tree := centroidTree%
  "67221325 1 1 a 1 1 a 67222293 67223245 134332017 a s 67222293 67222613 67222069 a s a r r 67222293 67223245 134332017 a 85605 r 67222613 67222069 a 87207 r a"
  "s r s 67221325 1 67221953 67221419 a r 0 67221523 67220977 a r s 67221953 67221419 a 83093 r 67221523 67220977 a 88827 r s r 0 67220883 67220345 a r"
  "67220723 s 67220883 67220345 a 84669 r 67220723 s r a s a"
private theorem band68LowPart199_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart199 ⟨⟨35/32,21/16⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart200 : Tree := centroidTree%
  "1 134332179 67222763 a r 1 67222937 67222373 a r s 134331713 134331341 s s 0 67222209 67221653 a r 134330961 s 67221701 67221305 s s a 67221389 67220967 s 1 s"
  "1 a a 134332179 67222763 a 67222937 67222373 a s 67222209 67221653 a 134330961 s a 134331713 134331341 s 67221701 67221305 s a s 67221389 67220967 s 67220545 s 67220275 67219381 s"
  "a a 67219725 r r"
private theorem band68LowPart200_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart200 ⟨⟨35/32,21/16⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart198 : Tree := .split .s band68LowPart199 band68LowPart200
private theorem band68LowPart198_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart198 ⟨⟨35/32,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart199_ok,band68LowPart200_ok⟩

private def band68LowPart192 : Tree := .split .a band68LowPart193 band68LowPart198
private theorem band68LowPart192_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart192 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart193_ok,band68LowPart198_ok⟩

private def band68LowPart190 : Tree := .split .s band68LowPart191 band68LowPart192
private theorem band68LowPart190_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart190 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart191_ok,band68LowPart192_ok⟩

private def band68LowPart202 : Tree := centroidTree%
  "106331 67219349 67217307 67219349 67218335 67218507 s 67218335 67218507 s r a s a s 67215195 67217307 67218071 67217079 a 67218071 67217079 a r s 67217307 67216395 a 67217307 67216395 a r"
  "67216085 67215087 a 67216085 67215087 a r s a s a"
private theorem band68LowPart202_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart202 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart204 : Tree := centroidTree%
  "67220345 67220573 s 67220101 s 67220021 67219523 s 67219025 s a 67218993 67217957 a 67217945 67216859 a s a 67219155 67218029 a 67218211 108169 a s 67217517 67216499 s a s 67216919"
  "67215877 a 67216385 s 67215441 67214215 s a 67215265 0 a s a"
private theorem band68LowPart204_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart204 ⟨⟨21/16,7/4⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart205 : Tree := centroidTree%
  "67220345 67220573 s 67220021 67219523 s a 67220101 67219025 a s 67218993 67217957 a 67217945 67216859 a s a 67219155 67218029 a 67218211 108169 a s 67217517 67216499 s a s 67216919"
  "67215877 a 67216385 s 67215441 67214215 s a 67215265 67212991 a s a"
private theorem band68LowPart205_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart205 ⟨⟨21/16,7/4⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart203 : Tree := .split .r band68LowPart204 band68LowPart205
private theorem band68LowPart203_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart203 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart204_ok,band68LowPart205_ok⟩

private def band68LowPart201 : Tree := .split .s band68LowPart202 band68LowPart203
private theorem band68LowPart201_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart201 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart202_ok,band68LowPart203_ok⟩

private def band68LowPart189 : Tree := .split .a band68LowPart190 band68LowPart201
private theorem band68LowPart189_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart189 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart190_ok,band68LowPart201_ok⟩

private def band68LowPart210 : Tree := centroidTree%
  "1 134335387 134334807 a r 1 134335107 134334517 a r s 1 134334827 134334225 a r 134334821 s s 1 134334225 134333639 a r 1 134333921 134333323 a r s 134333897 134333599"
  "s s a 1 134333051 67223595 a r 134333009 s 134332687 s 134332155 134331809 s 134331461 s a a 134334547 134333301 a 116269 114977 a s 114313 1 a 1 1 a"
  "s a s"
private theorem band68LowPart210_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart210 ⟨⟨7/8,35/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart211 : Tree := centroidTree%
  "134330969 1 s 1 s 1 a 1 1 a 1 1 a s 109813 s a"
private theorem band68LowPart211_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart211 ⟨⟨35/32,21/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart209 : Tree := .split .a band68LowPart210 band68LowPart211
private theorem band68LowPart209_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart209 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart210_ok,band68LowPart211_ok⟩

private def band68LowPart212 : Tree := centroidTree%
  "67217911 106615 a 0 s 0 a"
private theorem band68LowPart212_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart212 ⟨⟨21/16,7/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart208 : Tree := .split .a band68LowPart209 band68LowPart212
private theorem band68LowPart208_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart208 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart209_ok,band68LowPart212_ok⟩

private def band68LowPart213 : Tree := centroidTree%
  "134335387 134334807 a 134335107 134334517 a s 134334225 134333639 a 134333921 134333323 a s a 134334827 134334225 a 134334821 s 134333897 134333599 s a s 134333051 67223595 a 134333009 s 134332155 134331809"
  "s a 134332687 134331461 a s a 134335071 134332617 a s 134330969 67220909 a 112497 111251 a s 110839 109625 a 109995 108731 a s a 134330103 109813 a s a 67217911"
  "106615 a 107211 104577 a s 104157 101677 a 67212195 s a a 134328211 r"
private theorem band68LowPart213_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart213 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart207 : Tree := .split .r band68LowPart208 band68LowPart213
private theorem band68LowPart207_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart207 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart208_ok,band68LowPart213_ok⟩

private def band68LowPart214 : Tree := centroidTree%
  "115721 1 a 134334015 r 1 1 a 134333487 r s 115231 114703 s s 113643 113021 s 112399 s a 110937 108177 a 109499 106543 a s a 105377 102539 a"
  "105023 s 101197 a a"
private theorem band68LowPart214_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart214 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart206 : Tree := .split .s band68LowPart207 band68LowPart214
private theorem band68LowPart206_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart206 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart207_ok,band68LowPart214_ok⟩

private def band68LowPart188 : Tree := .split .s band68LowPart189 band68LowPart206
private theorem band68LowPart188_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart188 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart189_ok,band68LowPart206_ok⟩

private def band68LowPart2 : Tree := .split .a band68LowPart3 band68LowPart188
private theorem band68LowPart2_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart3_ok,band68LowPart188_ok⟩

private def band68LowPart0 : Tree := .split .s band68LowPart1 band68LowPart2
private theorem band68LowPart0_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart1_ok,band68LowPart2_ok⟩

private def band68LowPart217 : Tree := centroidTree%
  "67188041"
private theorem band68LowPart217_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart217 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart219 : Tree := centroidTree%
  "67210737 67200619 67210737 67205909 67208375 67209903 67209093 a 67209903 67209093 a r s 67208375 67208835 s a s a s a"
private theorem band68LowPart219_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart219 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart221 : Tree := centroidTree%
  "67200619 67205909 67208375 67207217 s 0 0 a 67207351 67206589 a r 67205595 s a s 67205909 0 0 a 67205827 67205063 a r 67203969 s 67204845 67202339 s a s a"
  "s"
private theorem band68LowPart221_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart221 ⟨⟨21/8,49/16⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart222 : Tree := centroidTree%
  "67200619 67203329 0 0 a s 67203329 0 s a 0 0 a s 67203329 0 s 0 s 0 a a 67203329 67205423 67204713 a 67204001 67203289 a a s 67203323"
  "0 s 67201797 0 s a s 0 67200267 0 a s a 0 r 0 r r s"
private theorem band68LowPart222_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart222 ⟨⟨49/16,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart220 : Tree := .split .a band68LowPart221 band68LowPart222
private theorem band68LowPart220_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart220 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart221_ok,band68LowPart222_ok⟩

private def band68LowPart218 : Tree := .split .a band68LowPart219 band68LowPart220
private theorem band68LowPart218_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart218 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart219_ok,band68LowPart220_ok⟩

private def band68LowPart216 : Tree := .split .s band68LowPart217 band68LowPart218
private theorem band68LowPart216_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart216 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart217_ok,band68LowPart218_ok⟩

private def band68LowPart226 : Tree := centroidTree%
  "67215195 67213009 67215009 67214107 a 67215009 67214107 a r s a 67213009 67213201 67212295 a 67213201 67212295 a r s 67213009 67211967 s a a 67215447 67214497 a 67215447 67214497 a r"
  "67214685 s 67214127 67212693 s a 67212229 67210321 a a s 67213357 67211259 a 67210699 99527 a s 67209151 67207031 a 67207449 s a s"
private theorem band68LowPart226_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart226 ⟨⟨7/4,35/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart227 : Tree := centroidTree%
  "67211349 67210489 a 67210157 s 67210199 0 s a 0 0 a s 67208483 0 s 0 s 0 a a 67211349 67210489 a 67210157 s 67210199 67208339 s a 67208405 67206481"
  "a s 67208483 67206517 s 67206761 a 67204551 67202613 a s a r 67206219 67202847 s 67201995 a s"
private theorem band68LowPart227_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart227 ⟨⟨35/16,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart225 : Tree := .split .a band68LowPart226 band68LowPart227
private theorem band68LowPart225_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart225 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart226_ok,band68LowPart227_ok⟩

private def band68LowPart228 : Tree := centroidTree%
  "67209453 98049 s 95509 s 95631 0 s a 90611 85541 a 0 s a"
private theorem band68LowPart228_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart228 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart224 : Tree := .split .s band68LowPart225 band68LowPart228
private theorem band68LowPart224_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart224 ⟨⟨7/4,21/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart225_ok,band68LowPart228_ok⟩

private def band68LowPart229 : Tree := centroidTree%
  "0 0 a 0 s 0 s 0 a 0 0 a 0 s a 67205035 67203305 a 67201571 67199833 a a 67201957 67198099 a s 67197735 67193451 a s 67199301 67194221"
  "s 67195841 67190327 s a 67189141 0 a s a r 0 0 a s"
private theorem band68LowPart229_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart229 ⟨⟨21/8,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band68LowPart223 : Tree := .split .a band68LowPart224 band68LowPart229
private theorem band68LowPart223_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart223 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart224_ok,band68LowPart229_ok⟩

private def band68LowPart215 : Tree := .split .s band68LowPart216 band68LowPart223
private theorem band68LowPart215_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowPart215 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart216_ok,band68LowPart223_ok⟩

def band68LowTree : Tree := .split .a band68LowPart0 band68LowPart215
private theorem band68LowTree_ok : accepts sharedFloor WideLog.register (1/16) band68Low band68LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band68LowPart0_ok,band68LowPart215_ok⟩

theorem band68Low_checked : check sharedFloor WideLog.register (1/16) band68Low band68LowTree band68Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band68LowTree_ok⟩

def band68Atlas : Atlas := .split 4 band68High band68HighTree (.low band68Low band68LowTree)

theorem band68_valid : band68Atlas.ValidWith (check sharedFloor WideLog.register) band68Range 1 := by
  exact ⟨by decide +kernel,by decide +kernel,band68High_checked,by decide +kernel,band68Low_checked⟩

end Borcea.FiniteExclusions.CriticalCover
