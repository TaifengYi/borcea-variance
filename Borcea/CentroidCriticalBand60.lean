import Borcea.CentroidCriticalTable

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def band60Range : Range := ⟨60,60,47,4,20597/10000⟩

def band60High : Band := ⟨59,59,10733/10000,40925/10000⟩

private def band60HighPart1 : Tree := centroidTree%
  "67210737"
private theorem band60HighPart1_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart1 ⟨⟨0,2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart5 : Tree := centroidTree%
  "0"
private theorem band60HighPart5_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart5 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart7 : Tree := centroidTree%
  "110485"
private theorem band60HighPart7_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart7 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart9 : Tree := centroidTree%
  "118057"
private theorem band60HighPart9_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart9 ⟨⟨1/2,3/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart11 : Tree := centroidTree%
  "67223245"
private theorem band60HighPart11_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart11 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart13 : Tree := centroidTree%
  "116245 0 117157 117609 118057 134335785 a s 117609 134335337 a 134335785 134335785 a s a s 116703 134334885 134334885 a s 134334431 134334431 a 134334885 0 a s a 134335337 134335337"
  "a 134335785 0 a s 0 0 a 0 s a s a 134335785 r r 115075 r s"
private theorem band60HighPart13_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart13 ⟨⟨3/4,7/8⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart14 : Tree := centroidTree%
  "0 67224183 67224647 67225109 0 a s 0 0 a 0 s a s 0 0 a 0 s 0 a 0 0 a s s 0 0 a 0 0 a"
  "s 0 s a 134335785 r r 134332967 r"
private theorem band60HighPart14_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart14 ⟨⟨7/8,1⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart12 : Tree := .split .a band60HighPart13 band60HighPart14
private theorem band60HighPart12_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart12 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart13_ok,band60HighPart14_ok⟩

private def band60HighPart10 : Tree := .split .s band60HighPart11 band60HighPart12
private theorem band60HighPart10_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart10 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart11_ok,band60HighPart12_ok⟩

private def band60HighPart8 : Tree := .split .a band60HighPart9 band60HighPart10
private theorem band60HighPart8_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart8 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart9_ok,band60HighPart10_ok⟩

private def band60HighPart6 : Tree := .split .s band60HighPart7 band60HighPart8
private theorem band60HighPart6_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart6 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart7_ok,band60HighPart8_ok⟩

private def band60HighPart4 : Tree := .split .a band60HighPart5 band60HighPart6
private theorem band60HighPart4_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart4 ⟨⟨0,1⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart5_ok,band60HighPart6_ok⟩

private def band60HighPart18 : Tree := centroidTree%
  "0"
private theorem band60HighPart18_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart18 ⟨⟨0,1/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart20 : Tree := centroidTree%
  "6"
private theorem band60HighPart20_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart20 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart22 : Tree := centroidTree%
  "2"
private theorem band60HighPart22_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart22 ⟨⟨1/4,3/8⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart25 : Tree := centroidTree%
  "2 122389 6 6 a 6 122807 123223 123015 134340951 s 122911 134340743 s 134340743 r 134340951 s a a 122371 r s a r s a"
private theorem band60HighPart25_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart25 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart27 : Tree := centroidTree%
  "6"
private theorem band60HighPart27_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart27 ⟨⟨3/8,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart29 : Tree := centroidTree%
  "6 6 a 6 0 a s"
private theorem band60HighPart29_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart29 ⟨⟨7/16,1/2⟩,⟨0,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart31 : Tree := centroidTree%
  "6 6 6 134341365 a s 134341571 134341777 s s a 6 6 a 6 6 a s 6 6 a 6 6 a s s 6 6 a 6 6 a"
  "s 6 6 a 6 6 a s s a 134341777 r a 134342185 134342591 s 134341981 134342185 s 134342591 s a 134341981 134341981 a 134342185 134342185 a s 134342389 134342433 s"
  "s 134341981 134341981 a 134342115 134341951 a s 134342137 s a a s 134342591 r"
private theorem band60HighPart31_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart31 ⟨⟨7/16,1/2⟩,⟨1/4,3/8⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart32 : Tree := centroidTree%
  "122319"
private theorem band60HighPart32_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart32 ⟨⟨7/16,1/2⟩,⟨3/8,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart30 : Tree := .split .r band60HighPart31 band60HighPart32
private theorem band60HighPart30_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart30 ⟨⟨7/16,1/2⟩,⟨1/4,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart31_ok,band60HighPart32_ok⟩

private def band60HighPart28 : Tree := .split .r band60HighPart29 band60HighPart30
private theorem band60HighPart28_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart28 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart29_ok,band60HighPart30_ok⟩

private def band60HighPart26 : Tree := .split .a band60HighPart27 band60HighPart28
private theorem band60HighPart26_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart26 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart27_ok,band60HighPart28_ok⟩

private def band60HighPart24 : Tree := .split .s band60HighPart25 band60HighPart26
private theorem band60HighPart24_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart24 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart25_ok,band60HighPart26_ok⟩

private def band60HighPart33 : Tree := centroidTree%
  "114563"
private theorem band60HighPart33_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart33 ⟨⟨3/8,1/2⟩,⟨1/2,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart23 : Tree := .split .r band60HighPart24 band60HighPart33
private theorem band60HighPart23_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart23 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart24_ok,band60HighPart33_ok⟩

private def band60HighPart21 : Tree := .split .a band60HighPart22 band60HighPart23
private theorem band60HighPart21_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart21 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart22_ok,band60HighPart23_ok⟩

private def band60HighPart19 : Tree := .split .s band60HighPart20 band60HighPart21
private theorem band60HighPart19_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart19 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart20_ok,band60HighPart21_ok⟩

private def band60HighPart17 : Tree := .split .a band60HighPart18 band60HighPart19
private theorem band60HighPart17_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart17 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart18_ok,band60HighPart19_ok⟩

private def band60HighPart36 : Tree := centroidTree%
  "2"
private theorem band60HighPart36_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart36 ⟨⟨0,1/4⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart39 : Tree := centroidTree%
  "2 2 2 2 6 a 2 134344725 121925 r 134344691 121891 r s a r s a s"
private theorem band60HighPart39_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart39 ⟨⟨1/4,3/8⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart41 : Tree := centroidTree%
  "2 6 a 6 6 a s 6 6 a 6 0 a s s 1 a"
private theorem band60HighPart41_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart41 ⟨⟨3/8,1/2⟩,⟨0,1/4⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart44 : Tree := centroidTree%
  "2 2 134342995 a 134343397 134343313 a s a 6 2 134343847 a s 134343579 134343263 a 134343533 134343215 a s a s 134342879 r 134342995 134342727 a 134342995 134342673 a s"
  "134342405 134342077 a 134342347 134342017 a s a 134342943 134342619 a 134342891 134342565 a s 134342289 134341957 a 134342233 134341897 a s a s 134342879 r a"
private theorem band60HighPart44_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart44 ⟨⟨3/8,1/2⟩,⟨1/4,3/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart45 : Tree := centroidTree%
  "6 134343805 a 134344075 134343761 a s 134344035 134343717 a 134343993 134343675 a s s 134343487 134343167 a 134343441 134343117 a s 134343397 134343069 a 134343351 134343021 a s s a 134342841"
  "134342511 a 134342789 134342455 a s 134342737 134342401 a 134342687 134342347 a s s 134342175 134341837 a 134342119 134341777 a s 134342167 134342111 s s a a"
private theorem band60HighPart45_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart45 ⟨⟨3/8,1/2⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart43 : Tree := .split .s band60HighPart44 band60HighPart45
private theorem band60HighPart43_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart43 ⟨⟨3/8,1/2⟩,⟨1/4,3/8⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart44_ok,band60HighPart45_ok⟩

private def band60HighPart46 : Tree := centroidTree%
  "122165"
private theorem band60HighPart46_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart46 ⟨⟨3/8,1/2⟩,⟨3/8,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart42 : Tree := .split .r band60HighPart43 band60HighPart46
private theorem band60HighPart42_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart42 ⟨⟨3/8,1/2⟩,⟨1/4,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart43_ok,band60HighPart46_ok⟩

private def band60HighPart40 : Tree := .split .r band60HighPart41 band60HighPart42
private theorem band60HighPart40_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart40 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart41_ok,band60HighPart42_ok⟩

private def band60HighPart38 : Tree := .split .a band60HighPart39 band60HighPart40
private theorem band60HighPart38_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart38 ⟨⟨1/4,1/2⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart39_ok,band60HighPart40_ok⟩

private def band60HighPart49 : Tree := centroidTree%
  "2 2 2 0 2 6 a r s 0 6 6 a r 0 6 0 a r s s s a 2 6 a 6 6 a s 6 0"
  "a 0 s s a"
private theorem band60HighPart49_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart49 ⟨⟨1/4,3/8⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart50 : Tree := centroidTree%
  "2 2 134344889 s 134344655 134344621 s 134344509 134344195 a 134344475 134344157 a s s a a 2 135393087 135393127 135393169 s s a 134344807 134344439 134344119 a 134344405 134344081 a s"
  "a 135785797 136441637 a 135785849 136441695 a s 134344369 134344043 a 134344333 0 a s a s 134342407 r a s 121839 r"
private theorem band60HighPart50_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart50 ⟨⟨1/4,3/8⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart48 : Tree := .split .r band60HighPart49 band60HighPart50
private theorem band60HighPart48_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart48 ⟨⟨1/4,3/8⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart49_ok,band60HighPart50_ok⟩

private def band60HighPart52 : Tree := centroidTree%
  "1 0 a 0 s"
private theorem band60HighPart52_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart52 ⟨⟨3/8,1/2⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart53 : Tree := centroidTree%
  "134344037 134343997 s 134343957 134343833 134343503 a s s 134343397 134343351 s 134343213 134342875 a 134343167 0 a s s a 134342559 r 134342635 134342293 a 134342683 s 134342633 s 134342055 134341941"
  "s a a 121839 r 134343791 134343459 a 134343751 134343417 a s 134343711 134343373 a 134343547 134343163 a s s 134343121 134342777 a 134343171 s 134343125 134342743 0 a s s a"
  "134339411 r 134342533 134341829 a 134342431 0 a s 134339411 r a s"
private theorem band60HighPart53_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart53 ⟨⟨3/8,1/2⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart51 : Tree := .split .r band60HighPart52 band60HighPart53
private theorem band60HighPart51_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart51 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart52_ok,band60HighPart53_ok⟩

private def band60HighPart47 : Tree := .split .a band60HighPart48 band60HighPart51
private theorem band60HighPart47_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart47 ⟨⟨1/4,1/2⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart48_ok,band60HighPart51_ok⟩

private def band60HighPart37 : Tree := .split .s band60HighPart38 band60HighPart47
private theorem band60HighPart37_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart37 ⟨⟨1/4,1/2⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart38_ok,band60HighPart47_ok⟩

private def band60HighPart35 : Tree := .split .a band60HighPart36 band60HighPart37
private theorem band60HighPart35_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart35 ⟨⟨0,1/2⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart36_ok,band60HighPart37_ok⟩

private def band60HighPart54 : Tree := centroidTree%
  "0 114215 0 113867 134331429 113701 113609 0 r s a s a s a"
private theorem band60HighPart54_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart54 ⟨⟨0,1/2⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart34 : Tree := .split .r band60HighPart35 band60HighPart54
private theorem band60HighPart34_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart34 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart35_ok,band60HighPart54_ok⟩

private def band60HighPart16 : Tree := .split .s band60HighPart17 band60HighPart34
private theorem band60HighPart16_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart16 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart17_ok,band60HighPart34_ok⟩

private def band60HighPart59 : Tree := centroidTree%
  "119823 121543 1 120689 120257 120689 134338417 r s a 121117 121331 0 s 0 a s 134339271 r 120903 134338845 134338845 a s 134338631 134338631 a 134338845 s a 134339059 134339059"
  "a 134339271 s 134339271 a s a 134339271 r 134339271 r s r a 114729 r s"
private theorem band60HighPart59_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart59 ⟨⟨1/2,5/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart61 : Tree := centroidTree%
  "0 0 a 118945 119823 119823 119385 134337333 134337551 s s a a s 118945 0 a 0 0 a s 134337551 r a 134337551 r r 114911 r"
private theorem band60HighPart61_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart61 ⟨⟨5/8,3/4⟩,⟨0,1⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart62 : Tree := centroidTree%
  "0 120257 120041 134337985 s a 120473 0 a 134338417 s 0 a s 0 0 a 0 s a 134338845 0 a 0 0 a s 0 a s 134339271 r"
  "134337985 134337985 a 134338417 134338315 a s 134337985 134337759 a 134337983 134337649 a s a 134338545 134338211 a 134338445 134338107 a s 134338013 134337907 s a s a 134339271 r r 114729"
  "r"
private theorem band60HighPart62_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart62 ⟨⟨5/8,3/4⟩,⟨0,1⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart60 : Tree := .split .s band60HighPart61 band60HighPart62
private theorem band60HighPart60_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart60 ⟨⟨5/8,3/4⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart61_ok,band60HighPart62_ok⟩

private def band60HighPart58 : Tree := .split .a band60HighPart59 band60HighPart60
private theorem band60HighPart58_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart58 ⟨⟨1/2,3/4⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart59_ok,band60HighPart60_ok⟩

private def band60HighPart67 : Tree := centroidTree%
  "6 0 a 1 s 0 a"
private theorem band60HighPart67_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart67 ⟨⟨1/2,5/8⟩,⟨0,1/4⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart70 : Tree := centroidTree%
  "122389 121967 121755 0 0 a s a 6 6 a 6 0 a s 0 a s 134340117 r a 122599 6 6 a s 6 6 a 6 6 a"
  "s s 6 6 a 6 6 a s 6 0 a 6 0 a s s a 134340951 r 6 0 a 0 0 a s 0 a 1 s 134340951"
  "r a s 134340951 r"
private theorem band60HighPart70_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart70 ⟨⟨1/2,9/16⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart71 : Tree := centroidTree%
  "134339483 134339483 a 134339695 134339695 a s 134339483 134339483 a 134339695 s a 134339907 134339907 a 134340117 134340117 a s 134340117 a s 134340535 134340511 a 134340765 0 a s s 134339695"
  "0 a 134340117 0 a s 0 0 a 0 s s a 134340951 r"
private theorem band60HighPart71_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart71 ⟨⟨9/16,5/8⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart69 : Tree := .split .a band60HighPart70 band60HighPart71
private theorem band60HighPart69_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart69 ⟨⟨1/2,5/8⟩,⟨1/4,3/8⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart70_ok,band60HighPart71_ok⟩

private def band60HighPart72 : Tree := centroidTree%
  "134340219"
private theorem band60HighPart72_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart72 ⟨⟨1/2,5/8⟩,⟨3/8,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart68 : Tree := .split .r band60HighPart69 band60HighPart72
private theorem band60HighPart68_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart68 ⟨⟨1/2,5/8⟩,⟨1/4,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart69_ok,band60HighPart72_ok⟩

private def band60HighPart66 : Tree := .split .r band60HighPart67 band60HighPart68
private theorem band60HighPart66_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart66 ⟨⟨1/2,5/8⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart67_ok,band60HighPart68_ok⟩

private def band60HighPart73 : Tree := centroidTree%
  "114563"
private theorem band60HighPart73_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart73 ⟨⟨1/2,5/8⟩,⟨1/2,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart65 : Tree := .split .r band60HighPart66 band60HighPart73
private theorem band60HighPart65_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart65 ⟨⟨1/2,5/8⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart66_ok,band60HighPart73_ok⟩

private def band60HighPart74 : Tree := centroidTree%
  "0 0 a 6 6 a 6 6 a s 0 0 a 0 s a 6 0 a 6 0 a s 0 a s 0 0 a 0 s s"
  "134342101 r 134341159 134341315 s 134341021 a 134341281 134340949 a s 134341213 0 a 134341143 0 a s s a 134342299 r 134340689 0 a 0 0 a s 0 a 0"
  "0 a s 134341029 r a 134340047 r r 114381 r"
private theorem band60HighPart74_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart74 ⟨⟨1/2,5/8⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart64 : Tree := .split .s band60HighPart65 band60HighPart74
private theorem band60HighPart64_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart64 ⟨⟨1/2,5/8⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart65_ok,band60HighPart74_ok⟩

private def band60HighPart75 : Tree := centroidTree%
  "0 134339687 134339355 a 134339599 134339263 a s 134339511 134339173 a 134339423 134339081 a s s 134339463 134339291 s s 134339019 134338683 a 134338925 134338585 a s 134338963 s 134338777 s a"
  "134338479 134338379 s 134337801 a 134338281 0 a s 0 0 a 0 s s a 134340219 r r 114563 r"
private theorem band60HighPart75_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart75 ⟨⟨5/8,3/4⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart63 : Tree := .split .a band60HighPart64 band60HighPart75
private theorem band60HighPart63_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart63 ⟨⟨1/2,3/4⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart64_ok,band60HighPart75_ok⟩

private def band60HighPart57 : Tree := .split .s band60HighPart58 band60HighPart63
private theorem band60HighPart57_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart57 ⟨⟨1/2,3/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart58_ok,band60HighPart63_ok⟩

private def band60HighPart78 : Tree := centroidTree%
  "0 134336231 134336231 a 134336673 134336673 a s 134336231 134336231 a 134336673 0 a s a 134337113 134337113 a 134337541 134337209 a s 134336997 0 a 134337019 s a s 134337565 134337453"
  "s 0 a 0 0 a s s 0 0 a 0 s 0 a 0 0 a s 0 s a 134338751 r r 114911 r"
private theorem band60HighPart78_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart78 ⟨⟨3/4,7/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart79 : Tree := centroidTree%
  "0 134335423 134334763 a 134335145 134334471 a s 134335169 s 134334097 134333429 a 134334105 s 134333805 s a r 134332639 r"
private theorem band60HighPart79_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart79 ⟨⟨7/8,1⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart77 : Tree := .split .a band60HighPart78 band60HighPart79
private theorem band60HighPart77_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart77 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart78_ok,band60HighPart79_ok⟩

private def band60HighPart80 : Tree := centroidTree%
  "0 134337115 134336423 a 134337175 s 134336955 s 134336021 a 134334623 134333205 a 134334693 s a r 134332291 r"
private theorem band60HighPart80_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart80 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart76 : Tree := .split .s band60HighPart77 band60HighPart80
private theorem band60HighPart76_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart76 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart77_ok,band60HighPart80_ok⟩

private def band60HighPart56 : Tree := .split .a band60HighPart57 band60HighPart76
private theorem band60HighPart56_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart56 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart57_ok,band60HighPart76_ok⟩

private def band60HighPart83 : Tree := centroidTree%
  "0 134341747 134341413 a 134341683 134341347 a s 0 0 a 0 s a 134341621 0 a 0 0 a s 0 a s 1 s 134342057 r 134340509 134339819 a 134340361"
  "134339659 a s 134340213 0 a 0 0 a s s a 134339893 r r 114215 r 0 134339117 134338405 a r 0 134338945 134338221 a r s 0 134339035 r 134338867"
  "s s 0 134337963 r 134337769 s 134337575 s a 114215 r a"
private theorem band60HighPart83_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart83 ⟨⟨1/2,3/4⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart84 : Tree := centroidTree%
  "134336517 134335039 a 114215 r 134336077 0 a 114051 r s 0 134331943 r 0 134331779 r s a"
private theorem band60HighPart84_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart84 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart82 : Tree := .split .a band60HighPart83 band60HighPart84
private theorem band60HighPart82_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart82 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart83_ok,band60HighPart84_ok⟩

private def band60HighPart86 : Tree := centroidTree%
  "0 134341357 134340645 a r 0 134341233 134340509 a r s 0 134339917 134339177 a r 0 134339769 134339017 a r s a 134338699 134337189 a a 113867 r 0 134331595 r"
  "0 134331595 r a a"
private theorem band60HighPart86_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart86 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart88 : Tree := centroidTree%
  "0 134341109 134340373 a 134340985 134340237 a s 134339877 134339473 0 a s a 134338361 0 s 0 a a r 0 a"
private theorem band60HighPart88_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart88 ⟨⟨1/2,1⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart90 : Tree := centroidTree%
  "134331429 134331429 a"
private theorem band60HighPart90_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart90 ⟨⟨1/2,1⟩,⟨1/2,3/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart92 : Tree := centroidTree%
  "134304669"
private theorem band60HighPart92_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart92 ⟨⟨1/2,1⟩,⟨3/4,7/8⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart94 : Tree := centroidTree%
  "0 0 63789 0 s a a"
private theorem band60HighPart94_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart94 ⟨⟨1/2,3/4⟩,⟨7/8,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart96 : Tree := centroidTree%
  "63789 63623 0 s 63623 0 63559 0 s a s a s 63789 63623 63559 63525 0 r s 63559 63525 0 r s a s 63623 63559 63525 0 r"
  "s 63559 63525 0 r s a s a s a"
private theorem band60HighPart96_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart96 ⟨⟨3/4,7/8⟩,⟨7/8,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart97 : Tree := centroidTree%
  "63789 63623 63559 63525 4 r s 63559 63525 4 r s a s 63623 63559 63525 4 r s 63559 63525 4 r s a s a s 63789 63623 63559"
  "63525 4 r s 63559 63525 4 r s a s 63623 63559 63525 4 r s 63559 63525 4 r s a s a s a"
private theorem band60HighPart97_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart97 ⟨⟨7/8,1⟩,⟨7/8,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart95 : Tree := .split .a band60HighPart96 band60HighPart97
private theorem band60HighPart95_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart95 ⟨⟨3/4,1⟩,⟨7/8,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart96_ok,band60HighPart97_ok⟩

private def band60HighPart93 : Tree := .split .a band60HighPart94 band60HighPart95
private theorem band60HighPart93_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart93 ⟨⟨1/2,1⟩,⟨7/8,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart94_ok,band60HighPart95_ok⟩

private def band60HighPart91 : Tree := .split .r band60HighPart92 band60HighPart93
private theorem band60HighPart91_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart91 ⟨⟨1/2,1⟩,⟨3/4,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart92_ok,band60HighPart93_ok⟩

private def band60HighPart89 : Tree := .split .r band60HighPart90 band60HighPart91
private theorem band60HighPart89_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart89 ⟨⟨1/2,1⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart90_ok,band60HighPart91_ok⟩

private def band60HighPart87 : Tree := .split .r band60HighPart88 band60HighPart89
private theorem band60HighPart87_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart87 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart88_ok,band60HighPart89_ok⟩

private def band60HighPart85 : Tree := .split .s band60HighPart86 band60HighPart87
private theorem band60HighPart85_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart85 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart86_ok,band60HighPart87_ok⟩

private def band60HighPart81 : Tree := .split .s band60HighPart82 band60HighPart85
private theorem band60HighPart81_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart81 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart82_ok,band60HighPart85_ok⟩

private def band60HighPart55 : Tree := .split .s band60HighPart56 band60HighPart81
private theorem band60HighPart55_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart55 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart56_ok,band60HighPart81_ok⟩

private def band60HighPart15 : Tree := .split .a band60HighPart16 band60HighPart55
private theorem band60HighPart15_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart15 ⟨⟨0,1⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart16_ok,band60HighPart55_ok⟩

private def band60HighPart3 : Tree := .split .s band60HighPart4 band60HighPart15
private theorem band60HighPart3_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart3 ⟨⟨0,1⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart4_ok,band60HighPart15_ok⟩

private def band60HighPart101 : Tree := centroidTree%
  "67219349 67215195 67219349 67217307 0 67218335 67218845 0 134328213 r s 67218845 0 s a s 67218335 67217823 0 s a 0 0 a s a r 134328213 r s a s"
  "a"
private theorem band60HighPart101_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart101 ⟨⟨1,3/2⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart104 : Tree := centroidTree%
  "67221325 67222293 0 67223245 67222771 134332109 s a 134331635 134332109 s 134332109 a a r s 134332109 r s 0 67221325 67221811 134331157 s 134331157 a 134331981 134331361 a s s 67220345"
  "67220837 134330189 s 134330189 a s 134331157 134330553 a 134330741 134330117 a s s a r 134332109 r a"
private theorem band60HighPart104_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart104 ⟨⟨1,5/4⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart105 : Tree := centroidTree%
  "0 0 134332579 r 134333047 s 134332579 134333047 s a 134333757 134333123 a s 134333423 134332773 a 134333089 134332425 a s s 134332847 134332219 a 134332485 134331843 a s 134332121 134331465 a"
  "134332087 s s a 134331589 134330957 a 134331197 134330551 a s 134330321 0 a 0 0 a s a 134331141 134330757 s 0 a s a r 134332967 r"
private theorem band60HighPart105_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart105 ⟨⟨1,5/4⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart103 : Tree := .split .s band60HighPart104 band60HighPart105
private theorem band60HighPart103_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart103 ⟨⟨1,5/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart104_ok,band60HighPart105_ok⟩

private def band60HighPart106 : Tree := centroidTree%
  "0 67220345 134329209 a 134330189 134329791 a s 134329209 0 134328713 r 0 134328835 r s a 134329191 0 a s a 134329941 134329327 a 134329491 0 a s 0 0 a"
  "0 s a s 0 0 a 0 s s 0 134328491 r 0 s 0 a 0 0 a s 0 a 0 0 a s 0 s a r 134332805"
  "r"
private theorem band60HighPart106_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart106 ⟨⟨5/4,3/2⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart102 : Tree := .split .a band60HighPart103 band60HighPart106
private theorem band60HighPart102_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart102 ⟨⟨1,3/2⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart103_ok,band60HighPart106_ok⟩

private def band60HighPart100 : Tree := .split .s band60HighPart101 band60HighPart102
private theorem band60HighPart100_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart100 ⟨⟨1,3/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart101_ok,band60HighPart102_ok⟩

private def band60HighPart108 : Tree := centroidTree%
  "67215195 0 67217307 67216261 0 0 a s a 0 0 a 0 s 0 a s 67216261 0 s 0 a 0 0 a s a r 134328213 r s 0"
  "67213009 67214111 0 s 0 a s 0 0 a 0 s s 67213009 0 0 a s 0 s a r 134328213 r a"
private theorem band60HighPart108_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart108 ⟨⟨3/2,2⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart109 : Tree := centroidTree%
  "0 0 a 0 s 134327119 r 0 134324769 r 0 134323567 r s a 0 134324951 r 0 134323867 r s 0 134322365 r 67212299 s a s 0 134322395 r"
  "0 134321075 r s 0 134320005 r 67209701 s a 67210891 67209571 s 67208261 a s a"
private theorem band60HighPart109_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart109 ⟨⟨3/2,2⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart107 : Tree := .split .s band60HighPart108 band60HighPart109
private theorem band60HighPart107_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart107 ⟨⟨3/2,2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart108_ok,band60HighPart109_ok⟩

private def band60HighPart99 : Tree := .split .a band60HighPart100 band60HighPart107
private theorem band60HighPart99_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart99 ⟨⟨1,2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart100_ok,band60HighPart107_ok⟩

private def band60HighPart111 : Tree := centroidTree%
  "0 134333075 134331731 a 134333051 s 134332421 s r 0 0 a 0 s 0 s a 134332639 r 0 134328325 r 0 134327471 r s 0 134326617 r 0 134325765 r"
  "s s 0 134325573 r 0 134324605 r s 0 134323637 r 104941 s s a a 0 134322783 r 67212835 s 67211097 a 102885 99829 a s 67208249 96517 a 96745"
  "0 a s a a"
private theorem band60HighPart111_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart111 ⟨⟨1,2⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart112 : Tree := centroidTree%
  "0 0 a 0 a 134331943 134331595 134330665 0 86821 0 134281287 4 4 45753 0 s a 45753 0 s 0 a a a r r s r 0 86821 0"
  "s 0 a r 0 a a s 0 0 a a s 0 0 a a s r"
private theorem band60HighPart112_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart112 ⟨⟨1,2⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart110 : Tree := .split .s band60HighPart111 band60HighPart112
private theorem band60HighPart110_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart110 ⟨⟨1,2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart111_ok,band60HighPart112_ok⟩

private def band60HighPart98 : Tree := .split .s band60HighPart99 band60HighPart110
private theorem band60HighPart98_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart98 ⟨⟨1,2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart99_ok,band60HighPart110_ok⟩

private def band60HighPart2 : Tree := .split .a band60HighPart3 band60HighPart98
private theorem band60HighPart2_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart2 ⟨⟨0,2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart3_ok,band60HighPart98_ok⟩

private def band60HighPart0 : Tree := .split .s band60HighPart1 band60HighPart2
private theorem band60HighPart0_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart0 ⟨⟨0,2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart1_ok,band60HighPart2_ok⟩

private def band60HighPart115 : Tree := centroidTree%
  "67188041"
private theorem band60HighPart115_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart115 ⟨⟨2,4⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart117 : Tree := centroidTree%
  "67200619 67210737 67205909 67208375 0 134319601 r 0 134319601 r a s s a 67205909 0 134317239 r 0 134318085 r s 0 134317239 r 0 134316237 r s a s 67205909"
  "0 s 67203329 0 s 0 s a 134319601 r a a s"
private theorem band60HighPart117_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart117 ⟨⟨2,3⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart119 : Tree := centroidTree%
  "67200619 67203329 0 0 r s 0 0 r 0 134310669 r s s 0 0 r 0 0 r s 0 0 r 0 0 r s s a 0 0"
  "r 0 0 r s 0 0 r 0 0 r s s 0 0 r 0 0 r s 0 0 r 67196201 s s a a s"
private theorem band60HighPart119_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart119 ⟨⟨3,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart120 : Tree := centroidTree%
  "67194733 67197761 67200619 0 0 r a 0 0 r 0 0 r a a s s 0 0 r 0 0 r s 0 0 r 0 0 r s a"
  "0 0 r 67194325 s 0 0 r 67192449 s a s 0 0 r 0 0 r s 0 0 r 0 0 r s a 0 0 r 67190569 s"
  "67192103 67188687 s a s a s"
private theorem band60HighPart120_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart120 ⟨⟨7/2,4⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart118 : Tree := .split .a band60HighPart119 band60HighPart120
private theorem band60HighPart118_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart118 ⟨⟨3,4⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart119_ok,band60HighPart120_ok⟩

private def band60HighPart116 : Tree := .split .a band60HighPart117 band60HighPart118
private theorem band60HighPart116_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart116 ⟨⟨2,4⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart117_ok,band60HighPart118_ok⟩

private def band60HighPart114 : Tree := .split .s band60HighPart115 band60HighPart116
private theorem band60HighPart114_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart114 ⟨⟨2,4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart115_ok,band60HighPart116_ok⟩

private def band60HighPart124 : Tree := centroidTree%
  "0 0 a 0 s 134323837 r 0 134321873 r 0 134320219 r s a 0 134320717 r 0 134319157 r s 0 134318537 r 67207993 s a s 0 134319953 r"
  "0 134318151 r s 0 134316347 r 67205681 s s 0 134317999 r 0 134316073 r s 67205285 67203359 s s a a 67208733 67207173 s 67206311 a 67205611 67202949 a s"
  "67203877 67201433 a 67200271 88719 a s a s"
private theorem band60HighPart124_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart124 ⟨⟨2,5/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart125 : Tree := centroidTree%
  "0 134316037 r 0 134313989 r s 0 134314067 r 67203031 s a 67203077 67200861 a s 67198981 67196519 a 67196617 s s 0 134312091 r 67200933 s 67201247 67198829 s a"
  "67198639 67196411 a s 67195689 0 s s a"
private theorem band60HighPart125_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart125 ⟨⟨5/2,3⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart123 : Tree := .split .a band60HighPart124 band60HighPart125
private theorem band60HighPart123_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart123 ⟨⟨2,3⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart124_ok,band60HighPart125_ok⟩

private def band60HighPart126 : Tree := centroidTree%
  "67199263 67196721 s 67197273 67194607 s a 67194177 67191941 a s 67195281 67193285 a 67191269 s a 0 0 a s 67191285 67189283 a 0 s 0 0 a 0 s a"
  "0 s a"
private theorem band60HighPart126_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart126 ⟨⟨3,4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart122 : Tree := .split .a band60HighPart123 band60HighPart126
private theorem band60HighPart122_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart122 ⟨⟨2,4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart123_ok,band60HighPart126_ok⟩

private def band60HighPart127 : Tree := centroidTree%
  "93627 90721 a 0 s 67198469 0 s a 0 s 0 0 a 0 s a 0 0 a a"
private theorem band60HighPart127_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart127 ⟨⟨2,4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60HighPart121 : Tree := .split .s band60HighPart122 band60HighPart127
private theorem band60HighPart121_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart121 ⟨⟨2,4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart122_ok,band60HighPart127_ok⟩

private def band60HighPart113 : Tree := .split .s band60HighPart114 band60HighPart121
private theorem band60HighPart113_ok : accepts sharedFloor WideLog.register (1) band60High band60HighPart113 ⟨⟨2,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart114_ok,band60HighPart121_ok⟩

def band60HighTree : Tree := .split .a band60HighPart0 band60HighPart113
private theorem band60HighTree_ok : accepts sharedFloor WideLog.register (1) band60High band60HighTree ⟨⟨0,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60HighPart0_ok,band60HighPart113_ok⟩

theorem band60High_checked : check sharedFloor WideLog.register (1) band60High band60HighTree band60Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band60HighTree_ok⟩

def band60Low : Band := ⟨59,59,20249/10000,40925/10000⟩

private def band60LowPart1 : Tree := centroidTree%
  "67210737"
private theorem band60LowPart1_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart1 ⟨⟨0,2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart5 : Tree := centroidTree%
  "2"
private theorem band60LowPart5_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart5 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart7 : Tree := centroidTree%
  "110485"
private theorem band60LowPart7_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart7 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart9 : Tree := centroidTree%
  "118057"
private theorem band60LowPart9_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart9 ⟨⟨1/2,3/4⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart11 : Tree := centroidTree%
  "67223245"
private theorem band60LowPart11_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart11 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart14 : Tree := centroidTree%
  "116245"
private theorem band60LowPart14_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart14 ⟨⟨3/4,7/8⟩,⟨0,1⟩,⟨11/16,23/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart17 : Tree := centroidTree%
  "117157 1 117609 118057 134335785 a 118057 134335785 a r s 117609 134335337 a 117609 134335337 a r 134335785 134335785 a 134335785 134335785 a r s a r s"
private theorem band60LowPart17_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart17 ⟨⟨3/4,13/16⟩,⟨0,1/2⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart18 : Tree := centroidTree%
  "1 116703 134334885 134334885 a 134334885 134334885 a r s 134334431 134334431 a 134334431 134334431 a r 134334885 134334885 a 134334885 134334885 a r s a r 1 134335337 134335337 a 134335337"
  "134335337 a r 134335785 134335785 a 134335785 134335785 a r s r 1 134335337 134335337 a 134335337 134335337 a r 134335785 134335741 a 134335785 134335741 a r s r a s"
private theorem band60LowPart18_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart18 ⟨⟨13/16,7/8⟩,⟨0,1/2⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart16 : Tree := .split .a band60LowPart17 band60LowPart18
private theorem band60LowPart16_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart16 ⟨⟨3/4,7/8⟩,⟨0,1/2⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart17_ok,band60LowPart18_ok⟩

private def band60LowPart19 : Tree := centroidTree%
  "117157 117609 118057 134335785 a 134335785 r s 117609 134335337 a 134335337 r 134335785 134335785 a 134335785 r s a s 116703 134334885 134334885 a 134334885 r s 134334431 134334431 a 134334431"
  "r 134334885 134334885 a 134334885 r s a 134335337 134335337 a 134335337 r 134335785 134335785 a 134335785 r s 134335337 134335337 a 134335337 r 134335785 134335741 a 134335785 r s a s"
  "a 94833 r"
private theorem band60LowPart19_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart19 ⟨⟨3/4,7/8⟩,⟨1/2,1⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart15 : Tree := .split .r band60LowPart16 band60LowPart19
private theorem band60LowPart15_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart15 ⟨⟨3/4,7/8⟩,⟨0,1⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart16_ok,band60LowPart19_ok⟩

private def band60LowPart13 : Tree := .split .s band60LowPart14 band60LowPart15
private theorem band60LowPart13_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart13 ⟨⟨3/4,7/8⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart14_ok,band60LowPart15_ok⟩

private def band60LowPart22 : Tree := centroidTree%
  "67224183 67224647 1 67225109 134333973 a 67225109 134333973 a r r s 1 67224647 134333511 a 67224647 134333511 a r 134333973 1 a 134333973 134333973 a r s r a s 1"
  "134334431 134334431 a 134334431 134334431 a r 134334885 1 a 134334885 134334885 a r s r 1 134335337 134335563 s r s 1 1 134334431 134334431 a r 134334885 s r 134335055"
  "s a s"
private theorem band60LowPart22_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart22 ⟨⟨7/8,15/16⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart23 : Tree := centroidTree%
  "67224183 1 67223715 1 134333047 134333047 a r s r a 1 1 134333511 134333511 a r 1 134333973 134333973 a r s r 1 134333511 134333973 s r a s 1"
  "134334431 134334557 s r 134334405 s 134334069 134333749 s a s"
private theorem band60LowPart23_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart23 ⟨⟨15/16,1⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart21 : Tree := .split .a band60LowPart22 band60LowPart23
private theorem band60LowPart21_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart21 ⟨⟨7/8,1⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart22_ok,band60LowPart23_ok⟩

private def band60LowPart26 : Tree := centroidTree%
  "67224183 67224647 67225109 134333973 a 134333973 r s 67224647 134333511 a 134333511 r 134333973 134333973 a 134333973 r s a s 67224183 67223715 134333047 134333047 a 134333047 r s a 134333511 134333511"
  "a 134333511 r 134333973 134333973 a 134333973 r s 134333511 134333973 s a s a"
private theorem band60LowPart26_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart26 ⟨⟨7/8,1⟩,⟨1/2,3/4⟩,⟨11/16,23/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart27 : Tree := centroidTree%
  "134334431 134334431 a 134334431 r 134334885 134334885 a 134334885 r s 134335337 134335563 s s 134334431 134334431 a 134334431 r 134334885 s 134335055 s a 134334431 134334557 s 134334405 s 134334069 134333749"
  "s a a"
private theorem band60LowPart27_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart27 ⟨⟨7/8,1⟩,⟨1/2,3/4⟩,⟨23/32,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart25 : Tree := .split .s band60LowPart26 band60LowPart27
private theorem band60LowPart25_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart25 ⟨⟨7/8,1⟩,⟨1/2,3/4⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart26_ok,band60LowPart27_ok⟩

private def band60LowPart28 : Tree := centroidTree%
  "98733"
private theorem band60LowPart28_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart28 ⟨⟨7/8,1⟩,⟨3/4,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart24 : Tree := .split .r band60LowPart25 band60LowPart28
private theorem band60LowPart24_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart24 ⟨⟨7/8,1⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart25_ok,band60LowPart28_ok⟩

private def band60LowPart20 : Tree := .split .r band60LowPart21 band60LowPart24
private theorem band60LowPart20_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart20 ⟨⟨7/8,1⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart21_ok,band60LowPart24_ok⟩

private def band60LowPart12 : Tree := .split .a band60LowPart13 band60LowPart20
private theorem band60LowPart12_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart12 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart13_ok,band60LowPart20_ok⟩

private def band60LowPart10 : Tree := .split .s band60LowPart11 band60LowPart12
private theorem band60LowPart10_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart10 ⟨⟨3/4,1⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart11_ok,band60LowPart12_ok⟩

private def band60LowPart8 : Tree := .split .a band60LowPart9 band60LowPart10
private theorem band60LowPart8_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart8 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart9_ok,band60LowPart10_ok⟩

private def band60LowPart6 : Tree := .split .s band60LowPart7 band60LowPart8
private theorem band60LowPart6_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart6 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart7_ok,band60LowPart8_ok⟩

private def band60LowPart4 : Tree := .split .a band60LowPart5 band60LowPart6
private theorem band60LowPart4_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart4 ⟨⟨0,1⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart5_ok,band60LowPart6_ok⟩

private def band60LowPart32 : Tree := centroidTree%
  "2"
private theorem band60LowPart32_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart32 ⟨⟨0,1/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart34 : Tree := centroidTree%
  "6"
private theorem band60LowPart34_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart34 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart36 : Tree := centroidTree%
  "2"
private theorem band60LowPart36_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart36 ⟨⟨1/4,3/8⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart40 : Tree := centroidTree%
  "2"
private theorem band60LowPart40_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart40 ⟨⟨3/8,7/16⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart42 : Tree := centroidTree%
  "122389"
private theorem band60LowPart42_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart42 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart44 : Tree := centroidTree%
  "6"
private theorem band60LowPart44_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart44 ⟨⟨7/16,15/32⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart46 : Tree := centroidTree%
  "122807 6 123223 1 a r s"
private theorem band60LowPart46_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart46 ⟨⟨15/32,1/2⟩,⟨0,1/4⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart48 : Tree := centroidTree%
  "122807"
private theorem band60LowPart48_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart48 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨53/64,107/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart50 : Tree := centroidTree%
  "123223 123015 123119 134340951 134340951 a 134340951 134340951 a r s 123119 134340951 134340951 a 134340951 134340951 a r s r s 122911 123015 134340743 a 123015 134340743 a r s 122911"
  "123015 134340743 a 123015 134340743 a r s r 134340847 134340847 a 134340847 134340847 a r 134340951 134340951 a 134340951 134340951 a r s 134340847 134340847 a 134340847 134340847 a r 134340951"
  "134340951 a 134340951 134340951 a r s r s a a"
private theorem band60LowPart50_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart50 ⟨⟨15/32,1/2⟩,⟨1/4,3/8⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart51 : Tree := centroidTree%
  "123223 123015 123119 134340951 134340951 a 134340951 134340951 a r s 123119 134340951 134340951 a 134340951 r s r s 122911 123015 134340743 a 123015 134340743 a r s 122911 123015 134340743"
  "a 134340743 r s r 134340847 134340847 a 134340847 134340847 a r 134340951 134340951 a 134340951 134340951 a r s 134340847 134340847 a 134340847 r 134340951 134340951 a 134340951 r s r"
  "s a a"
private theorem band60LowPart51_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart51 ⟨⟨15/32,1/2⟩,⟨3/8,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart49 : Tree := .split .r band60LowPart50 band60LowPart51
private theorem band60LowPart49_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart49 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart50_ok,band60LowPart51_ok⟩

private def band60LowPart47 : Tree := .split .s band60LowPart48 band60LowPart49
private theorem band60LowPart47_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart47 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart48_ok,band60LowPart49_ok⟩

private def band60LowPart45 : Tree := .split .r band60LowPart46 band60LowPart47
private theorem band60LowPart45_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart45 ⟨⟨15/32,1/2⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart46_ok,band60LowPart47_ok⟩

private def band60LowPart43 : Tree := .split .a band60LowPart44 band60LowPart45
private theorem band60LowPart43_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart43 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart44_ok,band60LowPart45_ok⟩

private def band60LowPart41 : Tree := .split .s band60LowPart42 band60LowPart43
private theorem band60LowPart41_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart41 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart42_ok,band60LowPart43_ok⟩

private def band60LowPart39 : Tree := .split .a band60LowPart40 band60LowPart41
private theorem band60LowPart39_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart39 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart40_ok,band60LowPart41_ok⟩

private def band60LowPart52 : Tree := centroidTree%
  "2 122389 134340951 s a"
private theorem band60LowPart52_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart52 ⟨⟨3/8,1/2⟩,⟨1/2,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart38 : Tree := .split .r band60LowPart39 band60LowPart52
private theorem band60LowPart38_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart38 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart39_ok,band60LowPart52_ok⟩

private def band60LowPart55 : Tree := centroidTree%
  "6"
private theorem band60LowPart55_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart55 ⟨⟨3/8,7/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart57 : Tree := centroidTree%
  "6 1 6 1 1 6 6 1 a s 6 1 a 1 s s r r a 1 1 6 6 1 a s 6 1 s 1 s 1"
  "a s r r 1 a s r r 1 a"
private theorem band60LowPart57_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart57 ⟨⟨7/16,1/2⟩,⟨0,1/4⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart61 : Tree := centroidTree%
  "2 6 6 6 6 134341365 a 6 134341365 a r 6 134341365 a 6 134341365 a r r 6 134341365 a 6 134341365 a r 6 134341365 a 134341365 r r"
  "r s a s a"
private theorem band60LowPart61_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart61 ⟨⟨7/16,15/32⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart64 : Tree := centroidTree%
  "6"
private theorem band60LowPart64_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart64 ⟨⟨7/16,29/64⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart66 : Tree := centroidTree%
  "6 6 134341467 a 6 134341467 a r 134341571 134341571 a 134341571 134341571 a r s 6 134341467 a 6 134341467 a r 134341571 134341571 a 134341571 134341571 a r s r"
  "a"
private theorem band60LowPart66_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart66 ⟨⟨29/64,15/32⟩,⟨1/4,3/8⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart67 : Tree := centroidTree%
  "6 134341673 a 6 134341673 a r 6 134341777 a 6 134341777 a r s 6 134341673 a 6 134341673 a r 6 134341777 a 6 134341777 a r s r 134341673"
  "134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777 a r s 134341673 134341673 a 134341673 134341673 a r 134341777 134341777 a 134341777 134341777 a r s r a"
private theorem band60LowPart67_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart67 ⟨⟨29/64,15/32⟩,⟨1/4,3/8⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart65 : Tree := .split .s band60LowPart66 band60LowPart67
private theorem band60LowPart65_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart65 ⟨⟨29/64,15/32⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart66_ok,band60LowPart67_ok⟩

private def band60LowPart63 : Tree := .split .a band60LowPart64 band60LowPart65
private theorem band60LowPart63_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart63 ⟨⟨7/16,15/32⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart64_ok,band60LowPart65_ok⟩

private def band60LowPart69 : Tree := centroidTree%
  "6"
private theorem band60LowPart69_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart69 ⟨⟨7/16,29/64⟩,⟨3/8,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart71 : Tree := centroidTree%
  "6 6 134341467 a 6 134341467 a r 134341571 134341571 a 134341571 134341571 a r s 6 134341467 a 134341467 r 134341571 134341571 a 134341571 r s r a"
private theorem band60LowPart71_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart71 ⟨⟨29/64,15/32⟩,⟨3/8,1/2⟩,⟨109/128,219/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart72 : Tree := centroidTree%
  "6 134341673 a 6 134341673 a r 6 134341777 a 6 134341777 a r s 6 134341673 a 134341673 r 6 134341777 a 134341777 r s r 134341673 134341673 a 134341673 134341673"
  "a r 134341777 134341777 a 134341777 134341777 a r s 134341673 134341673 a 134341673 r 134341777 134341777 a 134341777 r s r a"
private theorem band60LowPart72_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart72 ⟨⟨29/64,15/32⟩,⟨3/8,1/2⟩,⟨219/256,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart70 : Tree := .split .s band60LowPart71 band60LowPart72
private theorem band60LowPart70_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart70 ⟨⟨29/64,15/32⟩,⟨3/8,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart71_ok,band60LowPart72_ok⟩

private def band60LowPart68 : Tree := .split .a band60LowPart69 band60LowPart70
private theorem band60LowPart68_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart68 ⟨⟨7/16,15/32⟩,⟨3/8,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart69_ok,band60LowPart70_ok⟩

private def band60LowPart62 : Tree := .split .r band60LowPart63 band60LowPart68
private theorem band60LowPart62_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart62 ⟨⟨7/16,15/32⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart63_ok,band60LowPart68_ok⟩

private def band60LowPart60 : Tree := .split .s band60LowPart61 band60LowPart62
private theorem band60LowPart60_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart60 ⟨⟨7/16,15/32⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart61_ok,band60LowPart62_ok⟩

private def band60LowPart77 : Tree := centroidTree%
  "123431 134341261 134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s 134341261 134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s r"
  "s"
private theorem band60LowPart77_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart77 ⟨⟨15/32,61/128⟩,⟨1/4,3/8⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart78 : Tree := centroidTree%
  "123327 134341055 a 123327 134341055 a r 134341159 134341159 a 134341159 134341159 a r s 123327 134341055 a 123327 134341055 a r 134341159 134341159 a 134341159 134341159 a r s r 134341261"
  "134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s 134341261 134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s r s"
private theorem band60LowPart78_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart78 ⟨⟨61/128,31/64⟩,⟨1/4,3/8⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart76 : Tree := .split .a band60LowPart77 band60LowPart78
private theorem band60LowPart76_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart76 ⟨⟨15/32,31/64⟩,⟨1/4,3/8⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart77_ok,band60LowPart78_ok⟩

private def band60LowPart79 : Tree := centroidTree%
  "134341055 134341055 a 134341055 134341055 a r 134341159 134341159 a 134341159 134341159 a r s 134341055 134341055 a 134341055 134341055 a r 134341159 134341159 a 134341159 134341159 a r s r 134341261"
  "134341365 s 134341261 134341365 s r s 134341159 134341365 s a"
private theorem band60LowPart79_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart79 ⟨⟨31/64,1/2⟩,⟨1/4,3/8⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart75 : Tree := .split .a band60LowPart76 band60LowPart79
private theorem band60LowPart75_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart75 ⟨⟨15/32,1/2⟩,⟨1/4,3/8⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart76_ok,band60LowPart79_ok⟩

private def band60LowPart81 : Tree := centroidTree%
  "123431 134341261 134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s s 123327 134341055 a 123327 134341055 a r 134341159 134341159 a 134341159 134341159 a r s"
  "134341261 134341261 a 134341261 134341261 a r 134341365 134341365 a 134341365 134341365 a r s s a 134341055 134341055 a 134341055 134341055 a r 134341159 134341159 a 134341159 134341159 a r s"
  "134341261 134341365 s s 134341159 134341365 s a a"
private theorem band60LowPart81_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart81 ⟨⟨15/32,1/2⟩,⟨3/8,7/16⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart82 : Tree := centroidTree%
  "123431 123327 134341055 a 134341055 r 134341159 134341159 a 134341159 r s a 134341261 134341261 a 134341261 r 134341365 134341365 a 134341365 r s 134341261 134341261 a 134341261 r 134341365 134341365 a"
  "134341365 r s a s 134341055 134341055 a 134341055 r 134341159 134341159 a 134341159 r s 134341261 134341365 s s 134341159 134341365 s a a"
private theorem band60LowPart82_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart82 ⟨⟨15/32,1/2⟩,⟨7/16,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart80 : Tree := .split .r band60LowPart81 band60LowPart82
private theorem band60LowPart80_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart80 ⟨⟨15/32,1/2⟩,⟨3/8,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart81_ok,band60LowPart82_ok⟩

private def band60LowPart74 : Tree := .split .r band60LowPart75 band60LowPart80
private theorem band60LowPart74_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart74 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨27/32,109/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart75_ok,band60LowPart80_ok⟩

private def band60LowPart86 : Tree := centroidTree%
  "134341467 134341467 a 134341467 134341467 a r 134341571 134341571 a 134341571 134341571 a r s 134341467 134341467 a 134341467 134341467 a r 134341571 134341571 a 134341571 134341571 a r s r 134341673"
  "134341673 a 134341673 134341673 a r 134341777 s 134341673 134341673 a 134341673 134341673 a r 134341777 s r s"
private theorem band60LowPart86_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart86 ⟨⟨15/32,61/128⟩,⟨1/4,3/8⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart87 : Tree := centroidTree%
  "134341467 134341467 a 134341467 134341467 a r 134341571 134341571 a 134341571 134341571 a r s 134341467 134341467 a 134341467 r 134341571 134341571 a 134341571 r s r 134341673 134341673 a 134341673 134341673"
  "a r 134341777 s 134341673 134341673 a 134341673 r 134341777 s r s"
private theorem band60LowPart87_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart87 ⟨⟨15/32,61/128⟩,⟨3/8,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart85 : Tree := .split .r band60LowPart86 band60LowPart87
private theorem band60LowPart85_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart85 ⟨⟨15/32,61/128⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart86_ok,band60LowPart87_ok⟩

private def band60LowPart88 : Tree := centroidTree%
  "134341467 134341571 s 134341467 134341571 s r 134341777 s 134341467 134341571 s 134341467 134341571 s r 134341777 s r"
private theorem band60LowPart88_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart88 ⟨⟨61/128,31/64⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart84 : Tree := .split .a band60LowPart85 band60LowPart88
private theorem band60LowPart84_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart84 ⟨⟨15/32,31/64⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart85_ok,band60LowPart88_ok⟩

private def band60LowPart89 : Tree := centroidTree%
  "134341571 134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a r s 134341571 134341571 a 134341571 134341571 a r 134341777 134341777 a 134341777 134341777 a r s r"
private theorem band60LowPart89_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart89 ⟨⟨31/64,1/2⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart83 : Tree := .split .a band60LowPart84 band60LowPart89
private theorem band60LowPart83_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart83 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨109/128,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart84_ok,band60LowPart89_ok⟩

private def band60LowPart73 : Tree := .split .s band60LowPart74 band60LowPart83
private theorem band60LowPart73_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart73 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart74_ok,band60LowPart83_ok⟩

private def band60LowPart59 : Tree := .split .a band60LowPart60 band60LowPart73
private theorem band60LowPart59_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart59 ⟨⟨7/16,1/2⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart60_ok,band60LowPart73_ok⟩

private def band60LowPart93 : Tree := centroidTree%
  "6 6 6 134342083 a 6 134342083 a r 134342185 134342185 a 134342185 134342185 a r s 6 134342083 a 6 134342083 a r 134342185 134342185 a 134342185 134342185 a r s"
  "r 6 134342083 a 6 134342083 a r 134342185 134342185 a 134342185 134342185 a r s 134342185 r r a s"
private theorem band60LowPart93_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart93 ⟨⟨7/16,29/64⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart96 : Tree := centroidTree%
  "134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s r 134342083"
  "134342083 a 134342083 134342083 a r 134342185 134342185 a 134342185 134342185 a r s 134342083 134342083 a 134342083 134342083 a r 134342185 134342185 a 134342185 134342185 a r s r s"
private theorem band60LowPart96_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart96 ⟨⟨29/64,59/128⟩,⟨1/4,3/8⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart97 : Tree := centroidTree%
  "134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 r 134341981 134341981 a 134341981 r s r 134342083 134342083 a 134342083 134342083"
  "a r 134342185 134342185 a 134342185 134342185 a r s 134342185 r s"
private theorem band60LowPart97_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart97 ⟨⟨29/64,59/128⟩,⟨3/8,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart95 : Tree := .split .r band60LowPart96 band60LowPart97
private theorem band60LowPart95_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart95 ⟨⟨29/64,59/128⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart96_ok,band60LowPart97_ok⟩

private def band60LowPart98 : Tree := centroidTree%
  "134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s r 134342185"
  "s 134341879 134341879 a 134341879 134341879 a r 134341981 134341981 a 134341981 134341981 a r s 134341879 134341879 a 134341879 r 134341981 134341981 a 134341981 r s r 134342185 s r"
private theorem band60LowPart98_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart98 ⟨⟨59/128,15/32⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart94 : Tree := .split .a band60LowPart95 band60LowPart98
private theorem band60LowPart94_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart94 ⟨⟨29/64,15/32⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart95_ok,band60LowPart98_ok⟩

private def band60LowPart92 : Tree := .split .a band60LowPart93 band60LowPart94
private theorem band60LowPart92_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart92 ⟨⟨7/16,15/32⟩,⟨1/4,1/2⟩,⟨55/64,111/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart93_ok,band60LowPart94_ok⟩

private def band60LowPart102 : Tree := centroidTree%
  "6 6 134342389 a 6 134342389 a r s 6 6 134342389 a 6 134342389 a r s r 6 6 134342389 a 6 134342389 a r s 134342389 r r"
private theorem band60LowPart102_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart102 ⟨⟨7/16,57/128⟩,⟨1/4,1/2⟩,⟨111/128,223/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart103 : Tree := centroidTree%
  "6 134342491 a 6 134342491 a r 134342591 134342591 a 134342591 134342591 a r s 6 134342491 a 6 134342491 a r 134342591 134342591 a 134342591 134342591 a r s r 6"
  "134342491 a 6 134342491 a r 134342591 134342591 a 134342591 134342591 a r s 134342591 r r"
private theorem band60LowPart103_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart103 ⟨⟨7/16,57/128⟩,⟨1/4,1/2⟩,⟨223/256,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart101 : Tree := .split .s band60LowPart102 band60LowPart103
private theorem band60LowPart101_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart101 ⟨⟨7/16,57/128⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart102_ok,band60LowPart103_ok⟩

private def band60LowPart105 : Tree := centroidTree%
  "134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s 134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s r 134342491"
  "134342491 a 134342491 134342491 a r 134342591 s 134342491 134342491 a 134342491 134342491 a r 134342591 s r s"
private theorem band60LowPart105_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart105 ⟨⟨57/128,29/64⟩,⟨1/4,3/8⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart106 : Tree := centroidTree%
  "134342287 134342287 a 134342287 134342287 a r 134342389 134342389 a 134342389 134342389 a r s 134342389 r 134342491 134342491 a 134342491 134342491 a r 134342591 s 134342591 r s"
private theorem band60LowPart106_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart106 ⟨⟨57/128,29/64⟩,⟨3/8,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart104 : Tree := .split .r band60LowPart105 band60LowPart106
private theorem band60LowPart104_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart104 ⟨⟨57/128,29/64⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart105_ok,band60LowPart106_ok⟩

private def band60LowPart100 : Tree := .split .a band60LowPart101 band60LowPart104
private theorem band60LowPart100_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart100 ⟨⟨7/16,29/64⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart101_ok,band60LowPart104_ok⟩

private def band60LowPart107 : Tree := centroidTree%
  "134342287 134342389 s 134342287 134342389 s r 134342591 s 134342287 134342389 s 134342389 r 134342591 s r 134342571 a"
private theorem band60LowPart107_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart107 ⟨⟨29/64,15/32⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart99 : Tree := .split .a band60LowPart100 band60LowPart107
private theorem band60LowPart99_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart99 ⟨⟨7/16,15/32⟩,⟨1/4,1/2⟩,⟨111/128,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart100_ok,band60LowPart107_ok⟩

private def band60LowPart91 : Tree := .split .s band60LowPart92 band60LowPart99
private theorem band60LowPart91_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart91 ⟨⟨7/16,15/32⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart92_ok,band60LowPart99_ok⟩

private def band60LowPart108 : Tree := centroidTree%
  "134341981 134342185 s 134341981 134342185 s r 134342411 s 134342185 134342247 s a 134341981 134341981 a 134341981 134341981 a r 134342115 134341951 a 134342115 134341951 a r s 134341981 134341981 a 134341981"
  "134341981 a r 134342115 134341951 a 134342115 134341951 a r s r 134342085 134341921 a 134342085 134341921 a r 134342107 s 134342085 134341921 a 134342137 r 134342107 s r s a"
private theorem band60LowPart108_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart108 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart90 : Tree := .split .a band60LowPart91 band60LowPart108
private theorem band60LowPart90_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart90 ⟨⟨7/16,1/2⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart91_ok,band60LowPart108_ok⟩

private def band60LowPart58 : Tree := .split .s band60LowPart59 band60LowPart90
private theorem band60LowPart58_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart58 ⟨⟨7/16,1/2⟩,⟨1/4,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart59_ok,band60LowPart90_ok⟩

private def band60LowPart56 : Tree := .split .r band60LowPart57 band60LowPart58
private theorem band60LowPart56_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart56 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart57_ok,band60LowPart58_ok⟩

private def band60LowPart54 : Tree := .split .a band60LowPart55 band60LowPart56
private theorem band60LowPart54_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart54 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart55_ok,band60LowPart56_ok⟩

private def band60LowPart109 : Tree := centroidTree%
  "134342591"
private theorem band60LowPart109_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart109 ⟨⟨3/8,1/2⟩,⟨1/2,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart53 : Tree := .split .r band60LowPart54 band60LowPart109
private theorem band60LowPart53_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart53 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart54_ok,band60LowPart109_ok⟩

private def band60LowPart37 : Tree := .split .s band60LowPart38 band60LowPart53
private theorem band60LowPart37_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart37 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart38_ok,band60LowPart53_ok⟩

private def band60LowPart35 : Tree := .split .a band60LowPart36 band60LowPart37
private theorem band60LowPart35_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart35 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart36_ok,band60LowPart37_ok⟩

private def band60LowPart33 : Tree := .split .s band60LowPart34 band60LowPart35
private theorem band60LowPart33_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart33 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart34_ok,band60LowPart35_ok⟩

private def band60LowPart31 : Tree := .split .a band60LowPart32 band60LowPart33
private theorem band60LowPart31_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart31 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart32_ok,band60LowPart33_ok⟩

private def band60LowPart111 : Tree := centroidTree%
  "2"
private theorem band60LowPart111_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart111 ⟨⟨0,1/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart114 : Tree := centroidTree%
  "2 2 2 2 6 2 2 134344267 s 2 134344129 s 134344109 s a a r 2 2 2 134344129 a 2 134344129 a r s a 2 6 134344109 a"
  "6 134344109 a r 134344247 134344091 a 134344247 134344091 a r s a s 134344725 r r a s a 120575 r s"
private theorem band60LowPart114_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart114 ⟨⟨1/4,3/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart120 : Tree := centroidTree%
  "2 6 1 2 6 1 a 6 1 a s a 2 6 6 1 6 1 a r s s a 1 a s r r a"
private theorem band60LowPart120_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart120 ⟨⟨3/8,7/16⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart122 : Tree := centroidTree%
  "2"
private theorem band60LowPart122_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart122 ⟨⟨3/8,13/32⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart125 : Tree := centroidTree%
  "2"
private theorem band60LowPart125_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart125 ⟨⟨13/32,27/64⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart127 : Tree := centroidTree%
  "6"
private theorem band60LowPart127_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart127 ⟨⟨27/64,55/128⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart129 : Tree := centroidTree%
  "6 134342693 a 6 134342693 a r 6 134342795 a 6 134342795 a r s 6 134342693 a 6 134342693 a r 6 134342795 a 6 134342795 a r s r 134342895"
  "134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s r s"
private theorem band60LowPart129_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart129 ⟨⟨55/128,7/16⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart130 : Tree := centroidTree%
  "6 134342693 a 6 134342693 a r 6 134342795 a 6 134342795 a r s 134342795 r 134342895 134342895 a 134342895 134342895 a r 134342995 134342995 a 134342995 134342995 a r s"
  "134342995 r s"
private theorem band60LowPart130_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart130 ⟨⟨55/128,7/16⟩,⟨3/8,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart128 : Tree := .split .r band60LowPart129 band60LowPart130
private theorem band60LowPart128_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart128 ⟨⟨55/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart129_ok,band60LowPart130_ok⟩

private def band60LowPart126 : Tree := .split .a band60LowPart127 band60LowPart128
private theorem band60LowPart126_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart126 ⟨⟨27/64,7/16⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart127_ok,band60LowPart128_ok⟩

private def band60LowPart124 : Tree := .split .a band60LowPart125 band60LowPart126
private theorem band60LowPart124_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart124 ⟨⟨13/32,7/16⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart125_ok,band60LowPart126_ok⟩

private def band60LowPart133 : Tree := centroidTree%
  "2 6 6 6 134343285 a 6 134343285 a r s 6 6 134343285 a 6 134343285 a r s r s a"
private theorem band60LowPart133_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart133 ⟨⟨13/32,27/64⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart134 : Tree := centroidTree%
  "6 134343097 a 6 134343097 a r 134343197 134343151 a 134343197 134343151 a r s 6 134343097 a 6 134343097 a r 134343197 134343151 a 134343197 134343151 a r s r 134343219"
  "134343139 a 134343219 134343139 a r 134343229 s 134343219 134343139 a 134343219 134343139 a r 134343229 s r s 134343097 134343095 s 134343097 134343095 s r 134343081 s a"
private theorem band60LowPart134_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart134 ⟨⟨27/64,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart132 : Tree := .split .a band60LowPart133 band60LowPart134
private theorem band60LowPart132_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart132 ⟨⟨13/32,7/16⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart133_ok,band60LowPart134_ok⟩

private def band60LowPart135 : Tree := centroidTree%
  "2 6 6 6 134343285 a 134343389 r s 134343397 r s a 6 134343097 a 6 134343097 a r 134343197 134343151 a 134343197 134343151 a r s 134343197 r 134343219 134343139"
  "a 134343219 134343139 a r 134343229 s 134343241 r s 134343097 134343095 s 134343107 r 134343081 s a a"
private theorem band60LowPart135_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart135 ⟨⟨13/32,7/16⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart131 : Tree := .split .r band60LowPart132 band60LowPart135
private theorem band60LowPart131_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart131 ⟨⟨13/32,7/16⟩,⟨1/4,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart132_ok,band60LowPart135_ok⟩

private def band60LowPart123 : Tree := .split .s band60LowPart124 band60LowPart131
private theorem band60LowPart123_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart123 ⟨⟨13/32,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart124_ok,band60LowPart131_ok⟩

private def band60LowPart121 : Tree := .split .a band60LowPart122 band60LowPart123
private theorem band60LowPart121_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart121 ⟨⟨3/8,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart122_ok,band60LowPart123_ok⟩

private def band60LowPart119 : Tree := .split .r band60LowPart120 band60LowPart121
private theorem band60LowPart119_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart119 ⟨⟨3/8,7/16⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart120_ok,band60LowPart121_ok⟩

private def band60LowPart137 : Tree := centroidTree%
  "6 1 6 2 6 6 134343625 1 s s a a s 6 6 1 s s 1 a 1 a 1 s a r r"
private theorem band60LowPart137_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart137 ⟨⟨3/8,7/16⟩,⟨0,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart139 : Tree := centroidTree%
  "6 2 6 6 134343625 134343613 s 134343625 134343613 s r s 6 134343625 134343613 s 134342677 r s r a a s"
private theorem band60LowPart139_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart139 ⟨⟨3/8,13/32⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart142 : Tree := centroidTree%
  "6 6 6 134343397 a 6 134343397 a r s 6 6 134343397 a 6 134343397 a r s r s 134343489 134343465 s s 6 134343273 a 6 134343273 a r"
  "134343365 s 6 134343273 a 6 134343273 a r 134343365 s r 134343353 s 134343329 s a"
private theorem band60LowPart142_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart142 ⟨⟨13/32,27/64⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart143 : Tree := centroidTree%
  "134343217 134343057 a 134343217 134343057 a r 134343193 134343031 a 134343193 134343031 a r s 134343169 134343007 a 134343169 134343007 a r 134343143 134342981 a 134343143 134342981 a r s s"
private theorem band60LowPart143_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart143 ⟨⟨27/64,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart141 : Tree := .split .a band60LowPart142 band60LowPart143
private theorem band60LowPart141_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart141 ⟨⟨13/32,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart142_ok,band60LowPart143_ok⟩

private def band60LowPart144 : Tree := centroidTree%
  "6 6 6 134343397 a 134343501 r s 134343229 r s 6 134343273 a 134343377 r 134343365 s 134343377 r 134343353 s a 134343217 134343057 a 134343263 r 134343193 134343031 a 134343229"
  "r s a 134343489 134343329 a 134342961 r 134343465 134343305 a 134342677 r s 134343169 134343007 a 134342961 r 134343143 134342981 a 134342677 r s a s"
private theorem band60LowPart144_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart144 ⟨⟨13/32,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart140 : Tree := .split .r band60LowPart141 band60LowPart144
private theorem band60LowPart140_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart140 ⟨⟨13/32,7/16⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart141_ok,band60LowPart144_ok⟩

private def band60LowPart138 : Tree := .split .a band60LowPart139 band60LowPart140
private theorem band60LowPart138_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart138 ⟨⟨3/8,7/16⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart139_ok,band60LowPart140_ok⟩

private def band60LowPart136 : Tree := .split .r band60LowPart137 band60LowPart138
private theorem band60LowPart136_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart136 ⟨⟨3/8,7/16⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart137_ok,band60LowPart138_ok⟩

private def band60LowPart118 : Tree := .split .s band60LowPart119 band60LowPart136
private theorem band60LowPart118_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart118 ⟨⟨3/8,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart119_ok,band60LowPart136_ok⟩

private def band60LowPart147 : Tree := centroidTree%
  "1"
private theorem band60LowPart147_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart147 ⟨⟨7/16,1/2⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart150 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 s 134342693 134342693 a 134342693 134342693 a r 134342795 s r 134342973 s 134342947 s 134342795 134342811 s 134342785 s a 134342677 134342515 a"
  "134342677 134342515 a r 134342651 134342487 a 134342651 134342487 a r s 134342623 134342459 a 134342623 134342459 a r 134342595 134342431 a 134342595 134342431 a r s s a"
private theorem band60LowPart150_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart150 ⟨⟨7/16,15/32⟩,⟨1/4,3/8⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart151 : Tree := centroidTree%
  "134342693 134342693 a 134342693 134342693 a r 134342795 s 134342795 r 134342973 s 134342795 134342811 s a 134342677 134342515 a 134342727 r 134342651 134342487 a 134342699 r s a 134342947 134342785 a"
  "134342995 r 134342921 134342759 a 134342969 r s 134342623 134342459 a 134342673 r 134342595 134342431 a 134342645 r s a s"
private theorem band60LowPart151_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart151 ⟨⟨7/16,15/32⟩,⟨3/8,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart149 : Tree := .split .r band60LowPart150 band60LowPart151
private theorem band60LowPart149_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart149 ⟨⟨7/16,15/32⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart150_ok,band60LowPart151_ok⟩

private def band60LowPart152 : Tree := centroidTree%
  "134342353 134342189 a 134342353 134342189 a r 134342325 134342159 a 134342325 134342159 a r s 134342353 134342189 a 134342405 r 134342325 134342159 a 134342375 r s r 134342347 s 134342077 134342017 s"
  "a"
private theorem band60LowPart152_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart152 ⟨⟨15/32,1/2⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart148 : Tree := .split .a band60LowPart149 band60LowPart152
private theorem band60LowPart148_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart148 ⟨⟨7/16,1/2⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart149_ok,band60LowPart152_ok⟩

private def band60LowPart146 : Tree := .split .r band60LowPart147 band60LowPart148
private theorem band60LowPart146_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart146 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart147_ok,band60LowPart148_ok⟩

private def band60LowPart153 : Tree := centroidTree%
  "1 134342895 134342733 a 134342895 134342733 a r 134342869 134342705 a 134342869 134342705 a r s 134342895 134342733 a 134342943 r 134342869 134342705 a 134342917 r s r 134342843 134342679 a 134342843"
  "134342679 a r 134342867 s 134342843 134342679 a 134342891 r 134342867 s r s r 1 134342619 134342591 s 134342619 134342591 s r 134342565 s r a 1 134342289 134341957 a 134342289"
  "134341957 a r 134342233 134341897 a 134342233 134341897 a r s r a"
private theorem band60LowPart153_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart153 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart145 : Tree := .split .s band60LowPart146 band60LowPart153
private theorem band60LowPart145_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart145 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart146_ok,band60LowPart153_ok⟩

private def band60LowPart117 : Tree := .split .a band60LowPart118 band60LowPart145
private theorem band60LowPart117_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart117 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart118_ok,band60LowPart145_ok⟩

private def band60LowPart154 : Tree := centroidTree%
  "122833"
private theorem band60LowPart154_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart154 ⟨⟨3/8,1/2⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart116 : Tree := .split .r band60LowPart117 band60LowPart154
private theorem band60LowPart116_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart116 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart117_ok,band60LowPart154_ok⟩

private def band60LowPart158 : Tree := centroidTree%
  "6 1 1 6 6 134343749 s 134343739 s 1 a a 2 134343875 a 6 134343855 a s 1 a s 134343993 1 a 134343971 1 a s 1 a 1"
  "s s r r r 1 a"
private theorem band60LowPart158_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart158 ⟨⟨3/8,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart162 : Tree := centroidTree%
  "6 6 134343749 s 6 134343749 s r 134343739 s 134343603 a a 2 134343875 a 2 134343875 a r 6 134343855 a 6 134343855 a r s 134343717 134343557 a 134343717"
  "134343557 a r 134343695 134343535 a 134343695 134343535 a r s a s"
private theorem band60LowPart162_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart162 ⟨⟨3/8,13/32⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart163 : Tree := centroidTree%
  "134343443 134343281 a 134343443 134343281 a r 134343419 134343257 a 134343419 134343257 a r s 134343397 134343233 a 134343397 134343233 a r 134343373 134343209 a 134343373 134343209 a r s s 134343119"
  "134342955 a 134343119 134342955 a r 134343143 s 134343117 s a"
private theorem band60LowPart163_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart163 ⟨⟨13/32,7/16⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart161 : Tree := .split .a band60LowPart162 band60LowPart163
private theorem band60LowPart161_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart161 ⟨⟨3/8,7/16⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart162_ok,band60LowPart163_ok⟩

private def band60LowPart164 : Tree := centroidTree%
  "134343993 134343833 a 134343993 134343833 a r 134343971 134343813 a 134343971 134343813 a r s 134343951 134343791 a 134343951 134343791 a r 134343931 134343771 a 134343931 134343771 a r s s 134343673"
  "134343513 a 134343673 134343513 a r 134343651 134343489 a 134343651 134343489 a r s 134343675 134343653 s s a 134343397 134343069 a 134343351 134343021 a s a"
private theorem band60LowPart164_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart164 ⟨⟨3/8,7/16⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart160 : Tree := .split .s band60LowPart161 band60LowPart164
private theorem band60LowPart160_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart160 ⟨⟨3/8,7/16⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart161_ok,band60LowPart164_ok⟩

private def band60LowPart165 : Tree := centroidTree%
  "6 6 134343749 s 134343739 s 134343603 a a 134344075 134343761 a s 134343443 134343281 a 134343419 134343257 a s 134343441 s 134343119 134342955 a 134343143 s 134343117 s a a 134342407"
  "r 134344117 134343487 a s"
private theorem band60LowPart165_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart165 ⟨⟨3/8,7/16⟩,⟨3/8,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart159 : Tree := .split .r band60LowPart160 band60LowPart165
private theorem band60LowPart159_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart159 ⟨⟨3/8,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart160_ok,band60LowPart165_ok⟩

private def band60LowPart157 : Tree := .split .r band60LowPart158 band60LowPart159
private theorem band60LowPart157_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart157 ⟨⟨3/8,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart158_ok,band60LowPart159_ok⟩

private def band60LowPart166 : Tree := centroidTree%
  "1 134342841 134342511 a 134342841 134342511 a r 134342789 134342455 a 134342789 134342455 a r s r 1 134342737 134342401 a 134342835 r 134342687 134342347 a 134342785 r s r s 1"
  "134342175 134341837 a 134342175 134341837 a r 134342119 134341777 a 134342119 134341777 a r s r 134342167 s a"
private theorem band60LowPart166_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart166 ⟨⟨7/16,1/2⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart156 : Tree := .split .a band60LowPart157 band60LowPart166
private theorem band60LowPart156_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart156 ⟨⟨3/8,1/2⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart157_ok,band60LowPart166_ok⟩

private def band60LowPart167 : Tree := centroidTree%
  "120575"
private theorem band60LowPart167_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart167 ⟨⟨3/8,1/2⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart155 : Tree := .split .r band60LowPart156 band60LowPart167
private theorem band60LowPart155_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart155 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart156_ok,band60LowPart167_ok⟩

private def band60LowPart115 : Tree := .split .s band60LowPart116 band60LowPart155
private theorem band60LowPart115_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart115 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart116_ok,band60LowPart155_ok⟩

private def band60LowPart113 : Tree := .split .a band60LowPart114 band60LowPart115
private theorem band60LowPart113_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart113 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart114_ok,band60LowPart115_ok⟩

private def band60LowPart172 : Tree := centroidTree%
  "2"
private theorem band60LowPart172_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart172 ⟨⟨1/4,5/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart174 : Tree := centroidTree%
  "6 2 6 6 2 134344367 a r s 6 136965779 134344349 a r 6 136965811 1 a r s s 6 134344229 1 a r 6 1 1 a r s"
  "1 s a a 1 1567913 2 136441013 a 6 136441043 a s 136441437 136441467 s s a 136965843 1 a 1 s 1 s 1 a a r s r"
private theorem band60LowPart174_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart174 ⟨⟨5/16,3/8⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart176 : Tree := centroidTree%
  "2 6 2 134344367 a 2 134344367 a r s 134343697 r 136965779 134344349 a 136965779 134344349 a r 136965811 134344331 a 136965811 134344331 a r s 125417 r s 134344229 134344071"
  "a 134344229 134344071 a r 134344209 134344051 a 134344209 134344051 a r s 134343697 r 134344191 134344031 a 134344191 134344031 a r 134344213 s 134343145 r s a a"
private theorem band60LowPart176_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart176 ⟨⟨5/16,3/8⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart177 : Tree := centroidTree%
  "1567913 2 136441013 a 136441381 r 6 136441043 a 136441409 r s 124865 r 136441437 136441467 s 124309 r s a 136965843 134344313 a 134344509 r 134344493 s 124865 r 134344475 s"
  "134344195 a a"
private theorem band60LowPart177_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart177 ⟨⟨5/16,3/8⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart175 : Tree := .split .s band60LowPart176 band60LowPart177
private theorem band60LowPart175_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart175 ⟨⟨5/16,3/8⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart176_ok,band60LowPart177_ok⟩

private def band60LowPart173 : Tree := .split .r band60LowPart174 band60LowPart175
private theorem band60LowPart173_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart173 ⟨⟨5/16,3/8⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart174_ok,band60LowPart175_ok⟩

private def band60LowPart171 : Tree := .split .a band60LowPart172 band60LowPart173
private theorem band60LowPart171_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart171 ⟨⟨1/4,3/8⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart172_ok,band60LowPart173_ok⟩

private def band60LowPart178 : Tree := centroidTree%
  "118275"
private theorem band60LowPart178_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart178 ⟨⟨1/4,3/8⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart170 : Tree := .split .r band60LowPart171 band60LowPart178
private theorem band60LowPart170_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart170 ⟨⟨1/4,3/8⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart171_ok,band60LowPart178_ok⟩

private def band60LowPart181 : Tree := centroidTree%
  "2 2 6 2 1174735 a r s 2 2 1174735 a 123207 r s r 0 912747 1174781 a r 0 912789 1174829 a r s 135393169 r s a"
private theorem band60LowPart181_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart181 ⟨⟨1/4,5/16⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart182 : Tree := centroidTree%
  "6 1567965 1 a r 0 1568017 1 a r s 1 a 1 s 1567965 136441523 a 123769 r 1568017 136441581 a 123207 r s 1568069 136441637 a 122645 r 134345041"
  "s s 134344439 134344119 a 123769 r 134344405 134344081 a 123207 r s 134344369 134344043 a 122645 r 134344413 s s a r"
private theorem band60LowPart182_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart182 ⟨⟨5/16,3/8⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart180 : Tree := .split .a band60LowPart181 band60LowPart182
private theorem band60LowPart180_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart180 ⟨⟨1/4,3/8⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart181_ok,band60LowPart182_ok⟩

private def band60LowPart183 : Tree := centroidTree%
  "115929"
private theorem band60LowPart183_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart183 ⟨⟨1/4,3/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart179 : Tree := .split .r band60LowPart180 band60LowPart183
private theorem band60LowPart179_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart179 ⟨⟨1/4,3/8⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart180_ok,band60LowPart183_ok⟩

private def band60LowPart169 : Tree := .split .s band60LowPart170 band60LowPart179
private theorem band60LowPart169_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart169 ⟨⟨1/4,3/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart170_ok,band60LowPart179_ok⟩

private def band60LowPart184 : Tree := centroidTree%
  "1 134343911 134343749 a 134343911 134343749 a r 134343933 s 134343697 r 134343913 s 134343873 s 134343631 134343545 s a 134343305 134342973 a 134343397 r 134343259 134342923 a 134343145 r s 134343305"
  "134343261 s s a r 1 134342735 134342683 s r 134342633 s 134342055 a a 118275 r 1 134343791 134343459 a 123769 r 134343839 s r 134343799 s 115929 r 134343215 a"
  "1 134342533 134341829 a r 0 134342431 134341717 a r s 115929 r a s"
private theorem band60LowPart184_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart184 ⟨⟨3/8,1/2⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart168 : Tree := .split .a band60LowPart169 band60LowPart184
private theorem band60LowPart168_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart168 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart169_ok,band60LowPart184_ok⟩

private def band60LowPart112 : Tree := .split .s band60LowPart113 band60LowPart168
private theorem band60LowPart112_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart112 ⟨⟨1/4,1/2⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart113_ok,band60LowPart168_ok⟩

private def band60LowPart110 : Tree := .split .a band60LowPart111 band60LowPart112
private theorem band60LowPart110_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart110 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart111_ok,band60LowPart112_ok⟩

private def band60LowPart30 : Tree := .split .s band60LowPart31 band60LowPart110
private theorem band60LowPart30_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart30 ⟨⟨0,1/2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart31_ok,band60LowPart110_ok⟩

private def band60LowPart191 : Tree := centroidTree%
  "119823"
private theorem band60LowPart191_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart191 ⟨⟨1/2,5/8⟩,⟨0,1/2⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart193 : Tree := centroidTree%
  "121543"
private theorem band60LowPart193_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart193 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart195 : Tree := centroidTree%
  "120689"
private theorem band60LowPart195_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart195 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨25/32,51/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart197 : Tree := centroidTree%
  "1"
private theorem band60LowPart197_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart197 ⟨⟨9/16,5/8⟩,⟨0,1/4⟩,⟨51/64,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart199 : Tree := centroidTree%
  "121117 121331 121543 134339271 a 121543 134339271 a r s 121331 121543 134339271 a 121543 134339271 a r s r 121331 134339059 a 121331 134339059 a r 134339271 134339271 a 134339271 134339271"
  "a r s 121331 134339059 a 121331 134339059 a r 134339271 134339271 a 134339271 134339271 a r s r a s"
private theorem band60LowPart199_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart199 ⟨⟨9/16,19/32⟩,⟨1/4,1/2⟩,⟨51/64,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart200 : Tree := centroidTree%
  "120903 134338845 134338845 a 134338845 134338845 a r s 120903 134338845 134338845 a 134338845 134338845 a r s r 134339059 134339059 a 134339059 134339059 a r 134339271 s 134339059 134339059 a 134339059"
  "134339059 a r 134339271 s r s 134338631 134338631 a 134338631 134338631 a r 134338845 s 134338631 134338631 a 134338631 134338631 a r 134338845 s r 134339271 s a"
private theorem band60LowPart200_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart200 ⟨⟨19/32,5/8⟩,⟨1/4,1/2⟩,⟨51/64,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart198 : Tree := .split .a band60LowPart199 band60LowPart200
private theorem band60LowPart198_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart198 ⟨⟨9/16,5/8⟩,⟨1/4,1/2⟩,⟨51/64,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart199_ok,band60LowPart200_ok⟩

private def band60LowPart196 : Tree := .split .r band60LowPart197 band60LowPart198
private theorem band60LowPart196_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart196 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨51/64,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart197_ok,band60LowPart198_ok⟩

private def band60LowPart194 : Tree := .split .s band60LowPart195 band60LowPart196
private theorem band60LowPart194_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart194 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart195_ok,band60LowPart196_ok⟩

private def band60LowPart192 : Tree := .split .a band60LowPart193 band60LowPart194
private theorem band60LowPart192_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart192 ⟨⟨1/2,5/8⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart193_ok,band60LowPart194_ok⟩

private def band60LowPart190 : Tree := .split .s band60LowPart191 band60LowPart192
private theorem band60LowPart190_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart190 ⟨⟨1/2,5/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart191_ok,band60LowPart192_ok⟩

private def band60LowPart203 : Tree := centroidTree%
  "118945 1 119823 119823 119385 134337333 134337551 s 134337333 134337551 s r s a a r s"
private theorem band60LowPart203_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart203 ⟨⟨5/8,11/16⟩,⟨0,1/2⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart205 : Tree := centroidTree%
  "1 120257 120473 134338201 a 120473 134338201 a r 134338417 s 120473 134338201 a 120473 134338201 a r 134338417 s r s 120041 134337985 s 120041 134337985 s r 134338417 s a"
  "134337769 134337985 s 134337769 134337985 s r 134338417 s 134337985 134338417 s a a r"
private theorem band60LowPart205_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart205 ⟨⟨5/8,11/16⟩,⟨0,1/2⟩,⟨25/32,51/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart206 : Tree := centroidTree%
  "1 134338845 134338845 a 134338845 134338845 a r r 1 134339271 134339271 a 134339271 134339271 a r r s 1 134338845 134338845 a 134338845 134338845 a r 134339113 134338781 a 134339113 134338781"
  "a r s r a"
private theorem band60LowPart206_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart206 ⟨⟨5/8,11/16⟩,⟨0,1/2⟩,⟨51/64,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart204 : Tree := .split .s band60LowPart205 band60LowPart206
private theorem band60LowPart204_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart204 ⟨⟨5/8,11/16⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart205_ok,band60LowPart206_ok⟩

private def band60LowPart202 : Tree := .split .s band60LowPart203 band60LowPart204
private theorem band60LowPart202_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart202 ⟨⟨5/8,11/16⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart203_ok,band60LowPart204_ok⟩

private def band60LowPart208 : Tree := centroidTree%
  "1 118945 118503 134336673 s 118281 134336231 s 118281 134336231 s r 134336673 s a a r 1 119165 134337113 s 119165 134337113 s r 134337551 s r 1 134337113 134337551 s"
  "r a 1 134337113 134337113 a 134337113 134337113 a r 134337551 134337551 a 134337551 134337551 a r s r a s"
private theorem band60LowPart208_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart208 ⟨⟨11/16,3/4⟩,⟨0,1/2⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart209 : Tree := centroidTree%
  "1 134337985 134337985 a 134337985 134337985 a r 134338417 134338315 a 134338417 134338315 a r s r 1 134337985 134337759 a 134337985 134337759 a r 134337983 134337649 a 134337983 134337649 a r"
  "s r a 1 134338545 134338211 a 134338545 134338211 a r 134338445 134338107 a 134338445 134338107 a r s r 1 134338013 134337907 s r a s"
private theorem band60LowPart209_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart209 ⟨⟨11/16,3/4⟩,⟨0,1/2⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart207 : Tree := .split .s band60LowPart208 band60LowPart209
private theorem band60LowPart207_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart207 ⟨⟨11/16,3/4⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart208_ok,band60LowPart209_ok⟩

private def band60LowPart201 : Tree := .split .a band60LowPart202 band60LowPart207
private theorem band60LowPart201_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart201 ⟨⟨5/8,3/4⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart202_ok,band60LowPart207_ok⟩

private def band60LowPart189 : Tree := .split .a band60LowPart190 band60LowPart201
private theorem band60LowPart189_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart189 ⟨⟨1/2,3/4⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart190_ok,band60LowPart201_ok⟩

private def band60LowPart215 : Tree := centroidTree%
  "122389 1 a"
private theorem band60LowPart215_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart215 ⟨⟨1/2,9/16⟩,⟨0,1/4⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart217 : Tree := centroidTree%
  "122389"
private theorem band60LowPart217_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart217 ⟨⟨1/2,17/32⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart219 : Tree := centroidTree%
  "121967 121755 121967 134339695 a 121967 134339695 a r s 121755 121967 134339695 a 121967 134339695 a r s r a"
private theorem band60LowPart219_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart219 ⟨⟨17/32,9/16⟩,⟨1/4,1/2⟩,⟨13/16,105/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart220 : Tree := centroidTree%
  "122179 134339907 a 122179 134339907 a r 122179 134339907 a 122179 134339907 a r r 134340117 134340117 a 134340117 134340117 a r 134340117 134340117 a 134340117 134340117 a r r s 134339907"
  "134339907 a 134339907 134339907 a r 134340117 134340117 a 134340117 134340117 a r s 134339907 134339907 a 134339907 134339907 a r 134340117 134340117 a 134340117 134340117 a r s r a"
private theorem band60LowPart220_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart220 ⟨⟨17/32,9/16⟩,⟨1/4,1/2⟩,⟨105/128,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart218 : Tree := .split .s band60LowPart219 band60LowPart220
private theorem band60LowPart218_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart218 ⟨⟨17/32,9/16⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart219_ok,band60LowPart220_ok⟩

private def band60LowPart216 : Tree := .split .a band60LowPart217 band60LowPart218
private theorem band60LowPart216_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart216 ⟨⟨1/2,9/16⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart217_ok,band60LowPart218_ok⟩

private def band60LowPart214 : Tree := .split .r band60LowPart215 band60LowPart216
private theorem band60LowPart214_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart214 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart215_ok,band60LowPart216_ok⟩

private def band60LowPart222 : Tree := centroidTree%
  "1"
private theorem band60LowPart222_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart222 ⟨⟨1/2,9/16⟩,⟨0,1/4⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart225 : Tree := centroidTree%
  "122807 122599 122703 134340431 a 122703 134340431 a r 134340535 s 122703 134340431 a 122703 134340431 a r 134340535 s r s 122599 122703 134340431 a 122703 134340431 a r 134340535 s"
  "122703 134340431 a 122703 134340431 a r 134340535 s r s r a 122493 134340327 s 122493 134340327 s r 134340535 s 122493 134340327 s 122493 134340327 s r 134340535 s r"
  "134340327 134340535 s 134340327 134340535 s r a a"
private theorem band60LowPart225_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart225 ⟨⟨1/2,17/32⟩,⟨1/4,1/2⟩,⟨53/64,107/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart227 : Tree := centroidTree%
  "122911 134340639 a 122911 134340639 a r 134340743 s 122911 134340639 a 122911 134340639 a r 134340743 s r 134340951 s 122911 134340639 a 122911 134340639 a r 134340743 s 122911 134340639"
  "a 134340639 r 134340743 s r 134340951 s r 134340743 134340951 s 134340743 134340951 s r a"
private theorem band60LowPart227_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart227 ⟨⟨1/2,33/64⟩,⟨1/4,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart228 : Tree := centroidTree%
  "134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s 134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s r"
private theorem band60LowPart228_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart228 ⟨⟨33/64,17/32⟩,⟨1/4,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart226 : Tree := .split .a band60LowPart227 band60LowPart228
private theorem band60LowPart226_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart226 ⟨⟨1/2,17/32⟩,⟨1/4,1/2⟩,⟨107/128,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart227_ok,band60LowPart228_ok⟩

private def band60LowPart224 : Tree := .split .s band60LowPart225 band60LowPart226
private theorem band60LowPart224_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart224 ⟨⟨1/2,17/32⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart225_ok,band60LowPart226_ok⟩

private def band60LowPart230 : Tree := centroidTree%
  "134340327 134340327 a 134340327 134340327 a r 134340535 134340535 a 134340535 134340535 a r s 134340327 134340327 a 134340327 134340327 a r 134340535 134340535 a 134340535 134340535 a r s r 134340743"
  "134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s 134340743 134340743 a 134340743 134340743 a r 134340951 134340951 a 134340951 134340951 a r s r s"
private theorem band60LowPart230_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart230 ⟨⟨17/32,35/64⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart231 : Tree := centroidTree%
  "134340327 134340327 a 134340327 134340327 a r 134340535 134340535 a 134340535 134340535 a r s 134340327 134340327 a 134340327 134340327 a r 134340535 134340535 a 134340535 134340535 a r s r 134340743"
  "134340951 s 134340743 134340951 s r s"
private theorem band60LowPart231_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart231 ⟨⟨35/64,9/16⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart229 : Tree := .split .a band60LowPart230 band60LowPart231
private theorem band60LowPart229_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart229 ⟨⟨17/32,9/16⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart230_ok,band60LowPart231_ok⟩

private def band60LowPart223 : Tree := .split .a band60LowPart224 band60LowPart229
private theorem band60LowPart223_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart223 ⟨⟨1/2,9/16⟩,⟨1/4,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart224_ok,band60LowPart229_ok⟩

private def band60LowPart221 : Tree := .split .r band60LowPart222 band60LowPart223
private theorem band60LowPart221_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart221 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart222_ok,band60LowPart223_ok⟩

private def band60LowPart213 : Tree := .split .s band60LowPart214 band60LowPart221
private theorem band60LowPart213_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart213 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart214_ok,band60LowPart221_ok⟩

private def band60LowPart234 : Tree := centroidTree%
  "1"
private theorem band60LowPart234_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart234 ⟨⟨1/2,9/16⟩,⟨0,1/4⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart237 : Tree := centroidTree%
  "134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s 134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s r 134341571"
  "134341571 a 134341571 134341571 a r 134341777 134341687 a 134341777 134341687 a r s 134341571 134341571 a 134341571 134341571 a r 134341777 134341687 a 134341777 134341687 a r s r s"
private theorem band60LowPart237_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart237 ⟨⟨1/2,33/64⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart238 : Tree := centroidTree%
  "134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s 134341159 134341159 a 134341159 134341159 a r 134341365 134341365 a 134341365 134341365 a r s r 134341571"
  "134341577 s 134341571 134341577 s r s"
private theorem band60LowPart238_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart238 ⟨⟨33/64,17/32⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart236 : Tree := .split .a band60LowPart237 band60LowPart238
private theorem band60LowPart236_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart236 ⟨⟨1/2,17/32⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart237_ok,band60LowPart238_ok⟩

private def band60LowPart239 : Tree := centroidTree%
  "134341159 134341315 s 134341159 134341315 s r 134341281 s 134341021 a"
private theorem band60LowPart239_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart239 ⟨⟨17/32,9/16⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart235 : Tree := .split .a band60LowPart236 band60LowPart239
private theorem band60LowPart235_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart235 ⟨⟨1/2,9/16⟩,⟨1/4,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart236_ok,band60LowPart239_ok⟩

private def band60LowPart233 : Tree := .split .r band60LowPart234 band60LowPart235
private theorem band60LowPart233_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart233 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart234_ok,band60LowPart235_ok⟩

private def band60LowPart240 : Tree := centroidTree%
  "1 134341819 134341655 a 134341819 134341655 a r 134341841 s 134341819 134341655 a 134341819 134341655 a r 134341841 s r 134341809 s r 134341545 a 1 134341213 134340877 a 134341213 134340877 a"
  "r 134341143 134340805 a 134341143 134340805 a r s r a"
private theorem band60LowPart240_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart240 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart232 : Tree := .split .s band60LowPart233 band60LowPart240
private theorem band60LowPart232_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart232 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart233_ok,band60LowPart240_ok⟩

private def band60LowPart212 : Tree := .split .s band60LowPart213 band60LowPart232
private theorem band60LowPart212_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart212 ⟨⟨1/2,9/16⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart213_ok,band60LowPart232_ok⟩

private def band60LowPart244 : Tree := centroidTree%
  "1"
private theorem band60LowPart244_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart244 ⟨⟨9/16,5/8⟩,⟨0,1/4⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart247 : Tree := centroidTree%
  "134339483 134339483 a 134339483 134339483 a r 134339695 134339695 a 134339695 134339695 a r s 134339483 134339483 a 134339483 134339483 a r 134339695 134339695 a 134339695 134339695 a r s r 134339907"
  "134339907 a 134339907 134339907 a r 134340117 134340117 a 134340117 134340117 a r s 134339907 134339907 a 134339907 134339907 a r 134340117 134340117 a 134340117 134340117 a r s r s"
private theorem band60LowPart247_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart247 ⟨⟨9/16,37/64⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart248 : Tree := centroidTree%
  "134339483 134339483 a 134339483 134339483 a r 134339695 s 134339483 134339483 a 134339483 134339483 a r 134339695 s r 134340117 s"
private theorem band60LowPart248_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart248 ⟨⟨37/64,19/32⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart246 : Tree := .split .a band60LowPart247 band60LowPart248
private theorem band60LowPart246_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart246 ⟨⟨9/16,19/32⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart247_ok,band60LowPart248_ok⟩

private def band60LowPart249 : Tree := centroidTree%
  "134339695 134339695 a 134339695 134339695 a r 134340117 134339931 a 134340117 134339931 a r s"
private theorem band60LowPart249_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart249 ⟨⟨19/32,5/8⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart245 : Tree := .split .a band60LowPart246 band60LowPart249
private theorem band60LowPart245_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart245 ⟨⟨9/16,5/8⟩,⟨1/4,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart246_ok,band60LowPart249_ok⟩

private def band60LowPart243 : Tree := .split .r band60LowPart244 band60LowPart245
private theorem band60LowPart243_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart243 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨13/16,53/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart244_ok,band60LowPart245_ok⟩

private def band60LowPart250 : Tree := centroidTree%
  "1 134340535 134340511 a 134340535 134340511 a r r 1 134340765 134340433 a 134340765 134340433 a r r s 1 134340181 134339847 a 134340181 134339847 a r 134340099 134339763 a 134340099 134339763"
  "a r s r a"
private theorem band60LowPart250_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart250 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨53/64,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart242 : Tree := .split .s band60LowPart243 band60LowPart250
private theorem band60LowPart242_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart242 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart243_ok,band60LowPart250_ok⟩

private def band60LowPart251 : Tree := centroidTree%
  "1 134340689 134340355 a 134340689 134340355 a r 134340615 134340277 a 134340615 134340277 a r s r 1 134340539 134340199 a 134340539 134340199 a r 134340465 134340121 a 134340465 134340121 a r"
  "s r s 1 134340017 134339679 a 134340017 134339679 a r 134339937 134339593 a 134339937 134339593 a r s r 134339979 s a"
private theorem band60LowPart251_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart251 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart241 : Tree := .split .s band60LowPart242 band60LowPart251
private theorem band60LowPart241_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart241 ⟨⟨9/16,5/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart242_ok,band60LowPart251_ok⟩

private def band60LowPart211 : Tree := .split .a band60LowPart212 band60LowPart241
private theorem band60LowPart211_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart211 ⟨⟨1/2,5/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart212_ok,band60LowPart241_ok⟩

private def band60LowPart253 : Tree := centroidTree%
  "1 134339687 134339355 a 134339687 134339355 a r 134339599 134339263 a 134339599 134339263 a r s r 1 134339511 134339173 a 134339511 134339173 a r 134339423 134339081 a 134339423 134339081 a r"
  "s r s 1 134339019 134338683 a 134339019 134338683 a r 134338925 134338585 a 134338925 134338585 a r s r 134338963 s a 1 134339463 134338777 a r 1 134339291 134338591 a"
  "r s s"
private theorem band60LowPart253_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart253 ⟨⟨5/8,11/16⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart254 : Tree := centroidTree%
  "1 134338479 134338379 s r 134338281 s 134337801 134337589 s a 1 134338081 134337377 a r 1 134337883 134337167 a r s s"
private theorem band60LowPart254_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart254 ⟨⟨11/16,3/4⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart252 : Tree := .split .a band60LowPart253 band60LowPart254
private theorem band60LowPart252_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart252 ⟨⟨5/8,3/4⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart253_ok,band60LowPart254_ok⟩

private def band60LowPart210 : Tree := .split .a band60LowPart211 band60LowPart252
private theorem band60LowPart210_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart210 ⟨⟨1/2,3/4⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart211_ok,band60LowPart252_ok⟩

private def band60LowPart188 : Tree := .split .s band60LowPart189 band60LowPart210
private theorem band60LowPart188_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart188 ⟨⟨1/2,3/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart189_ok,band60LowPart210_ok⟩

private def band60LowPart258 : Tree := centroidTree%
  "1 134336231 134336231 a 134336231 134336231 a r r 1 134336673 134336673 a 134336673 134336673 a r r s 1 134336231 134336231 a 134336231 134336231 a r 134336673 134336673 a 134336673 134336673"
  "a r s r a 1 134337113 134337113 a 134337113 134337113 a r 134337541 134337209 a 134337541 134337209 a r s r 1 134336997 134336667 a 134336997 134336667 a r 134337019 s"
  "r a s 1 134337565 134337453 s r 134337341 s 134336899 134336661 s a s"
private theorem band60LowPart258_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart258 ⟨⟨3/4,13/16⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart259 : Tree := centroidTree%
  "1 134336231 134336231 a 134336231 134336231 a r 134336605 s r 134336479 s 1 134336079 134335947 s r 134335815 s a 1 134336227 134335549 a r 1 134335975 134335285 a r s"
  "s"
private theorem band60LowPart259_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart259 ⟨⟨13/16,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart257 : Tree := .split .a band60LowPart258 band60LowPart259
private theorem band60LowPart257_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart257 ⟨⟨3/4,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart258_ok,band60LowPart259_ok⟩

private def band60LowPart260 : Tree := centroidTree%
  "1 134335423 134334763 a r 1 134335145 134334471 a r s 1 134334867 134334177 a r 0 134334587 134333885 a r s s 1 134334097 134333429 a r 1 134333791 134333107 a"
  "r s 0 134333485 134332787 a r 134333505 s s a"
private theorem band60LowPart260_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart260 ⟨⟨7/8,1⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart256 : Tree := .split .a band60LowPart257 band60LowPart260
private theorem band60LowPart256_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart256 ⟨⟨3/4,1⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart257_ok,band60LowPart260_ok⟩

private def band60LowPart261 : Tree := centroidTree%
  "1 134337115 134336423 a r 1 134336891 134336185 a r s 1 134336665 134335947 a r 134336735 s s 1 134335725 134335019 a r 0 134335473 134334755 a r s 134335529 134335285"
  "s s a 0 134334309 134333593 a r 134334351 s 134334079 s 134333205 134332905 s 134332605 s a a"
private theorem band60LowPart261_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart261 ⟨⟨3/4,1⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart255 : Tree := .split .s band60LowPart256 band60LowPart261
private theorem band60LowPart255_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart255 ⟨⟨3/4,1⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart256_ok,band60LowPart261_ok⟩

private def band60LowPart187 : Tree := .split .a band60LowPart188 band60LowPart255
private theorem band60LowPart187_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart187 ⟨⟨1/2,1⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart188_ok,band60LowPart255_ok⟩

private def band60LowPart265 : Tree := centroidTree%
  "1 134341747 134341413 a 134341747 134341413 a r 134341683 134341347 a 134341683 134341347 a r s r 1 134341621 134341281 a 134341621 134341281 a r 134341557 134341215 a 134341557 134341215 a r"
  "s r s 1 134341075 134340733 a 134341075 134340733 a r 134341005 134340661 a 134341005 134340661 a r s r 134341053 s a 1 134341605 134340917 a r 1 134341481 134340781 a"
  "r s s 134340509 134340361 s 134340213 s 134339819 134339499 s a a"
private theorem band60LowPart265_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart265 ⟨⟨1/2,5/8⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart266 : Tree := centroidTree%
  "1 134339117 134338405 a r 1 134338945 134338221 a r s 134339035 134338867 s s 1 134337685 134336955 a r 134337769 s 134337575 s a"
private theorem band60LowPart266_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart266 ⟨⟨5/8,3/4⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart264 : Tree := .split .a band60LowPart265 band60LowPart266
private theorem band60LowPart264_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart264 ⟨⟨1/2,3/4⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart265_ok,band60LowPart266_ok⟩

private def band60LowPart267 : Tree := centroidTree%
  "1 134341357 134340645 a r 1 134341233 134340509 a r s 0 134341109 134340373 a r 134341215 s s 134340165 134340021 s 134339877 s a 134338699 134337189 a 134338361 134336801 a s"
  "a"
private theorem band60LowPart267_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart267 ⟨⟨1/2,3/4⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart263 : Tree := .split .s band60LowPart264 band60LowPart267
private theorem band60LowPart263_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart263 ⟨⟨1/2,3/4⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart264_ok,band60LowPart267_ok⟩

private def band60LowPart268 : Tree := centroidTree%
  "134336517 134335039 a 134336077 134334547 a s 134335639 1 a 0 s s 134333533 1 s 0 s 1 a a"
private theorem band60LowPart268_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart268 ⟨⟨3/4,1⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart262 : Tree := .split .a band60LowPart263 band60LowPart268
private theorem band60LowPart262_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart262 ⟨⟨1/2,1⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart263_ok,band60LowPart268_ok⟩

private def band60LowPart186 : Tree := .split .s band60LowPart187 band60LowPart262
private theorem band60LowPart186_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart186 ⟨⟨1/2,1⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart187_ok,band60LowPart262_ok⟩

private def band60LowPart274 : Tree := centroidTree%
  "119823 121543 120689 121117 121331 134339271 s 121331 134339059 a 134339271 s a s 120903 134338845 134338845 a s 134339059 134339059 a 134339271 s s 134338631 134338631 a 134338845 s 134339271 s"
  "a a 134339271 r 118523 r s a s"
private theorem band60LowPart274_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart274 ⟨⟨1/2,5/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart276 : Tree := centroidTree%
  "118945 119823 119823 119385 134337333 134337551 s 134337551 r s a a s 118945 118503 134336673 s 118281 134336231 s 134336673 s a a 119165 134337113 s 134337551 s 134337113 134337551 s"
  "a 134337113 134337113 a 134337551 134337551 a s a s 134337551 r a"
private theorem band60LowPart276_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart276 ⟨⟨5/8,3/4⟩,⟨1/2,3/4⟩,⟨3/4,25/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart277 : Tree := centroidTree%
  "120257 120473 134338201 a 134338201 r 134338417 s s 120041 134337985 s 134338417 s a 134337769 134337985 s 134338417 s 134337985 134338417 s a a 134338845 134338845 a 134339271 134339271 a s"
  "134338845 134338845 a 134339113 134338781 a s a s 134337985 134337985 a 134338417 134338315 a s 134337985 134337759 a 134337983 134337649 a s a 134338545 134338211 a 134338577 s 134338013 134337907 s"
  "a s 134339125 r a 134337413 r"
private theorem band60LowPart277_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart277 ⟨⟨5/8,3/4⟩,⟨1/2,3/4⟩,⟨25/32,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart275 : Tree := .split .s band60LowPart276 band60LowPart277
private theorem band60LowPart275_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart275 ⟨⟨5/8,3/4⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart276_ok,band60LowPart277_ok⟩

private def band60LowPart273 : Tree := .split .a band60LowPart274 band60LowPart275
private theorem band60LowPart273_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart273 ⟨⟨1/2,3/4⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart274_ok,band60LowPart275_ok⟩

private def band60LowPart278 : Tree := centroidTree%
  "122389 134340117 a 134340951 s 134340117 134340117 a 134340951 s a 134340047 134338737 a a 134342591 134340165 a s"
private theorem band60LowPart278_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart278 ⟨⟨1/2,3/4⟩,⟨1/2,3/4⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart272 : Tree := .split .s band60LowPart273 band60LowPart278
private theorem band60LowPart272_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart272 ⟨⟨1/2,3/4⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart273_ok,band60LowPart278_ok⟩

private def band60LowPart279 : Tree := centroidTree%
  "109183"
private theorem band60LowPart279_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart279 ⟨⟨1/2,3/4⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart271 : Tree := .split .r band60LowPart272 band60LowPart279
private theorem band60LowPart271_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart271 ⟨⟨1/2,3/4⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart272_ok,band60LowPart279_ok⟩

private def band60LowPart283 : Tree := centroidTree%
  "134336231 134336231 a 134336673 134336673 a s 134336231 134336231 a 134336673 134336673 a s a 134337113 134337113 a 134337541 134337209 a s 134336997 134336667 a 134337019 s a s 134336231 134336231 a"
  "134336605 s 134336479 s 134336079 134335947 s 134335815 s a a 134337551 r 134337565 134337453 s 134337341 s 134336899 134336661 s a 134336227 134335549 a 134335975 134335285 a s a s"
private theorem band60LowPart283_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart283 ⟨⟨3/4,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart284 : Tree := centroidTree%
  "134335423 134334763 a 134335145 134334471 a s 134334097 134333429 a 134333791 134333107 a s a 134334867 134334177 a 134334587 134333885 a s 134333485 134332787 a 134333505 s a s 134336261 r"
private theorem band60LowPart284_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart284 ⟨⟨7/8,1⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart282 : Tree := .split .a band60LowPart283 band60LowPart284
private theorem band60LowPart282_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart282 ⟨⟨3/4,1⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart283_ok,band60LowPart284_ok⟩

private def band60LowPart285 : Tree := centroidTree%
  "109183"
private theorem band60LowPart285_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart285 ⟨⟨3/4,1⟩,⟨3/4,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart281 : Tree := .split .r band60LowPart282 band60LowPart285
private theorem band60LowPart281_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart281 ⟨⟨3/4,1⟩,⟨1/2,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart282_ok,band60LowPart285_ok⟩

private def band60LowPart286 : Tree := centroidTree%
  "134337913 134335215 a"
private theorem band60LowPart286_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart286 ⟨⟨3/4,1⟩,⟨1/2,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart280 : Tree := .split .s band60LowPart281 band60LowPart286
private theorem band60LowPart280_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart280 ⟨⟨3/4,1⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart281_ok,band60LowPart286_ok⟩

private def band60LowPart270 : Tree := .split .a band60LowPart271 band60LowPart280
private theorem band60LowPart270_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart270 ⟨⟨1/2,1⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart271_ok,band60LowPart280_ok⟩

private def band60LowPart287 : Tree := centroidTree%
  "134340561 134338053 a"
private theorem band60LowPart287_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart287 ⟨⟨1/2,1⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart269 : Tree := .split .s band60LowPart270 band60LowPart287
private theorem band60LowPart269_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart269 ⟨⟨1/2,1⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart270_ok,band60LowPart287_ok⟩

private def band60LowPart185 : Tree := .split .r band60LowPart186 band60LowPart269
private theorem band60LowPart185_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart185 ⟨⟨1/2,1⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart186_ok,band60LowPart269_ok⟩

private def band60LowPart29 : Tree := .split .a band60LowPart30 band60LowPart185
private theorem band60LowPart29_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart29 ⟨⟨0,1⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart30_ok,band60LowPart185_ok⟩

private def band60LowPart3 : Tree := .split .s band60LowPart4 band60LowPart29
private theorem band60LowPart3_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart3 ⟨⟨0,1⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart4_ok,band60LowPart29_ok⟩

private def band60LowPart292 : Tree := centroidTree%
  "67219349"
private theorem band60LowPart292_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart292 ⟨⟨1,5/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart294 : Tree := centroidTree%
  "67215195"
private theorem band60LowPart294_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart294 ⟨⟨5/4,3/2⟩,⟨0,1⟩,⟨1/2,9/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart296 : Tree := centroidTree%
  "67219349"
private theorem band60LowPart296_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart296 ⟨⟨5/4,11/8⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart298 : Tree := centroidTree%
  "67217307"
private theorem band60LowPart298_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart298 ⟨⟨11/8,3/2⟩,⟨0,1⟩,⟨9/16,19/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart301 : Tree := centroidTree%
  "67218335 0 67218845 67219349 67219097 0 67219209 67219061 a r 67219209 67219061 a 67219209 67219061 a r r s a s 67218845 0 67219045 67218899 a r 67218999 s 67219045 67218899 a"
  "67219045 67218899 a r 67218999 s r 67218837 67218703 s 67218837 67218703 s r a s a r s"
private theorem band60LowPart301_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart301 ⟨⟨11/8,23/16⟩,⟨0,1/2⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart302 : Tree := centroidTree%
  "0 67218335 67217823 67218335 67218223 a 67218335 67218223 a r s a r 0 67218591 67218679 s 67218591 67218679 s r 67218523 a 67218543 67218249 a 67218543 67218249 a r s 67218233"
  "67217941 a 67218233 67217941 a r 67217955 67217659 a 67217955 67217659 a r s a r s"
private theorem band60LowPart302_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart302 ⟨⟨23/16,3/2⟩,⟨0,1/2⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart300 : Tree := .split .a band60LowPart301 band60LowPart302
private theorem band60LowPart300_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart300 ⟨⟨11/8,3/2⟩,⟨0,1/2⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart301_ok,band60LowPart302_ok⟩

private def band60LowPart304 : Tree := centroidTree%
  "67218335 67218845 67219349 67219097 67219209 67219061 a 67219209 67219061 a r s a 134328213 r s 67218845 67219045 67218899 a 67219045 67218899 a r 67218999 s 134327995 r 67218837 67218703 s 67218837"
  "67218703 s r a s a 66303 r s"
private theorem band60LowPart304_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart304 ⟨⟨11/8,23/16⟩,⟨1/2,1⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart305 : Tree := centroidTree%
  "67218335 67217823 67218335 67218223 a 134327199 r s a 58685 r 67218591 67218679 s 134327677 r 67218523 a 67218543 67218249 a 67218543 67218249 a r s 67218233 67217941 a 67218233 67217941 a"
  "r 67217955 67217659 a 67217955 67217659 a r s a 67773 r s"
private theorem band60LowPart305_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart305 ⟨⟨23/16,3/2⟩,⟨1/2,1⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart303 : Tree := .split .a band60LowPart304 band60LowPart305
private theorem band60LowPart303_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart303 ⟨⟨11/8,3/2⟩,⟨1/2,1⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart304_ok,band60LowPart305_ok⟩

private def band60LowPart299 : Tree := .split .r band60LowPart300 band60LowPart303
private theorem band60LowPart299_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart299 ⟨⟨11/8,3/2⟩,⟨0,1⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart300_ok,band60LowPart303_ok⟩

private def band60LowPart297 : Tree := .split .s band60LowPart298 band60LowPart299
private theorem band60LowPart297_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart297 ⟨⟨11/8,3/2⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart298_ok,band60LowPart299_ok⟩

private def band60LowPart295 : Tree := .split .a band60LowPart296 band60LowPart297
private theorem band60LowPart295_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart295 ⟨⟨5/4,3/2⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart296_ok,band60LowPart297_ok⟩

private def band60LowPart293 : Tree := .split .s band60LowPart294 band60LowPart295
private theorem band60LowPart293_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart293 ⟨⟨5/4,3/2⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart294_ok,band60LowPart295_ok⟩

private def band60LowPart291 : Tree := .split .a band60LowPart292 band60LowPart293
private theorem band60LowPart291_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart291 ⟨⟨1,3/2⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart292_ok,band60LowPart293_ok⟩

private def band60LowPart309 : Tree := centroidTree%
  "67221325 1 1 a 67222293 67223245 67222771 134332109 s a s 67222293 134331635 134332109 s 134332109 a s a r s 67221325 1 67221811 134331157 s r 134331981 s 134331157 134331361 s"
  "a s 1 67220345 67220837 134330189 s 134330189 a s 134331157 134330553 a 134330741 134330117 a s s r a a"
private theorem band60LowPart309_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart309 ⟨⟨1,5/4⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart311 : Tree := centroidTree%
  "1 1 134332579 134332579 a r 134333047 s 134332579 134333047 s a 134333757 134333123 a s 134333423 134332773 a 134333089 134332425 a s s r 1 134332847 134332219 a r 1 134332485"
  "134331843 a r s 0 134332121 134331465 a r 0 134331759 134331089 a r s s a"
private theorem band60LowPart311_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart311 ⟨⟨1,9/8⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart312 : Tree := centroidTree%
  "0 134331589 134330957 a r 0 134331197 134330551 a r s 0 134330807 134330145 a r 134330757 s s 0 134330321 134329683 a r 0 134329901 134329249 a r s 1 s"
  "a"
private theorem band60LowPart312_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart312 ⟨⟨9/8,5/4⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart310 : Tree := .split .a band60LowPart311 band60LowPart312
private theorem band60LowPart310_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart310 ⟨⟨1,5/4⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart311_ok,band60LowPart312_ok⟩

private def band60LowPart308 : Tree := .split .s band60LowPart309 band60LowPart310
private theorem band60LowPart308_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart308 ⟨⟨1,5/4⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart309_ok,band60LowPart310_ok⟩

private def band60LowPart315 : Tree := centroidTree%
  "1 67220345 134329209 a 134330189 134329791 a s 134329941 134329327 a 134329491 134328863 a s s 134329043 1 a 1 s 1 s s r"
private theorem band60LowPart315_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart315 ⟨⟨5/4,21/16⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart319 : Tree := centroidTree%
  "134329209 134329191 s"
private theorem band60LowPart319_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart319 ⟨⟨21/16,43/32⟩,⟨0,1/2⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart322 : Tree := centroidTree%
  "0"
private theorem band60LowPart322_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart322 ⟨⟨43/32,11/8⟩,⟨0,1/4⟩,⟨5/8,41/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart324 : Tree := centroidTree%
  "67219599 0 67219723 67219781 s r 67219723 67219781 s 67219723 67219781 s r r 67219693 a s 0 67219599 67219523 a r 67219599 67219523 a 67219599 67219523 a r r 0 67219545"
  "67219395 a r 67219545 67219395 a 67219545 67219395 a r r s a"
private theorem band60LowPart324_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart324 ⟨⟨43/32,11/8⟩,⟨1/4,1/2⟩,⟨5/8,81/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart325 : Tree := centroidTree%
  "0 67219719 67219569 a r 0 67219593 67219443 a r s 67219719 67219569 a 67219719 67219569 a r 67219593 67219443 a 67219593 67219443 a r s r 0 67219419 67219269 a r"
  "67219377 s 67219419 67219269 a 67219419 67219269 a r 67219377 s r a"
private theorem band60LowPart325_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart325 ⟨⟨43/32,11/8⟩,⟨1/4,1/2⟩,⟨81/128,41/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart323 : Tree := .split .s band60LowPart324 band60LowPart325
private theorem band60LowPart323_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart323 ⟨⟨43/32,11/8⟩,⟨1/4,1/2⟩,⟨5/8,41/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart324_ok,band60LowPart325_ok⟩

private def band60LowPart321 : Tree := .split .r band60LowPart322 band60LowPart323
private theorem band60LowPart321_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart321 ⟨⟨43/32,11/8⟩,⟨0,1/2⟩,⟨5/8,41/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart322_ok,band60LowPart323_ok⟩

private def band60LowPart326 : Tree := centroidTree%
  "0 67219555 67219431 s 67219555 67219431 s r 67219305 s r 0 67219251 67218999 s r a"
private theorem band60LowPart326_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart326 ⟨⟨43/32,11/8⟩,⟨0,1/2⟩,⟨41/64,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart320 : Tree := .split .s band60LowPart321 band60LowPart326
private theorem band60LowPart320_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart320 ⟨⟨43/32,11/8⟩,⟨0,1/2⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart321_ok,band60LowPart326_ok⟩

private def band60LowPart318 : Tree := .split .a band60LowPart319 band60LowPart320
private theorem band60LowPart318_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart318 ⟨⟨21/16,11/8⟩,⟨0,1/2⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart319_ok,band60LowPart320_ok⟩

private def band60LowPart327 : Tree := centroidTree%
  "134328713 0 67219057 67218747 a 67219057 67218747 a r 67218809 67218495 a 67218809 67218495 a r s r a 0 1 67218739 a r s"
private theorem band60LowPart327_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart327 ⟨⟨21/16,11/8⟩,⟨0,1/2⟩,⟨21/32,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart317 : Tree := .split .s band60LowPart318 band60LowPart327
private theorem band60LowPart317_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart317 ⟨⟨21/16,11/8⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart318_ok,band60LowPart327_ok⟩

private def band60LowPart328 : Tree := centroidTree%
  "0 1 67218245 a r 0 1 67217753 a r s 0 1 67217259 a r 67217831 s s"
private theorem band60LowPart328_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart328 ⟨⟨21/16,11/8⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart316 : Tree := .split .s band60LowPart317 band60LowPart328
private theorem band60LowPart316_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart316 ⟨⟨21/16,11/8⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart317_ok,band60LowPart328_ok⟩

private def band60LowPart314 : Tree := .split .a band60LowPart315 band60LowPart316
private theorem band60LowPart314_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart314 ⟨⟨5/4,11/8⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart315_ok,band60LowPart316_ok⟩

private def band60LowPart333 : Tree := centroidTree%
  "0 0 67219375 67219227 a r 0 67219247 67219097 a r s 67219375 67219227 a 67219375 67219227 a r 67219247 67219097 a 67219247 67219097 a r s r 67219205 67219077 s 67219205"
  "67219077 s r s 67219163 67219033 s 67219163 67219033 s r 67218903 s a 67218867 67218569 a 67218867 67218569 a r 67218603 67218303 a 67218603 67218303 a r s a r"
private theorem band60LowPart333_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart333 ⟨⟨11/8,23/16⟩,⟨0,1/2⟩,⟨5/8,41/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart334 : Tree := centroidTree%
  "0 67218949 67218645 a 67218949 67218645 a r 67218693 67218385 a 67218693 67218385 a r s r 0 67218341 67218035 a 67218341 67218035 a r 67218253 s r a"
private theorem band60LowPart334_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart334 ⟨⟨11/8,23/16⟩,⟨0,1/2⟩,⟨41/64,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart332 : Tree := .split .s band60LowPart333 band60LowPart334
private theorem band60LowPart332_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart332 ⟨⟨11/8,23/16⟩,⟨0,1/2⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart333_ok,band60LowPart334_ok⟩

private def band60LowPart335 : Tree := centroidTree%
  "0 67218273 67217975 a 67218273 67217975 a r 67218001 67217699 a 67218001 67217699 a r s r 0 67217851 67217573 s r a 0 67217907 67217297 a r s"
private theorem band60LowPart335_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart335 ⟨⟨23/16,3/2⟩,⟨0,1/2⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart331 : Tree := .split .a band60LowPart332 band60LowPart335
private theorem band60LowPart331_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart331 ⟨⟨11/8,3/2⟩,⟨0,1/2⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart332_ok,band60LowPart335_ok⟩

private def band60LowPart336 : Tree := centroidTree%
  "0 67218613 67218359 s r 67218105 s 67217991 67217469 s a 0 67217369 67216745 a r 0 67216831 67216193 a r s a"
private theorem band60LowPart336_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart336 ⟨⟨11/8,3/2⟩,⟨0,1/2⟩,⟨21/32,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart330 : Tree := .split .s band60LowPart331 band60LowPart336
private theorem band60LowPart330_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart330 ⟨⟨11/8,3/2⟩,⟨0,1/2⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart331_ok,band60LowPart336_ok⟩

private def band60LowPart337 : Tree := centroidTree%
  "0 67217597 67216947 a r 0 67217089 67216423 a r s 67216665 67216135 s a 67216957 67215607 a s"
private theorem band60LowPart337_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart337 ⟨⟨11/8,3/2⟩,⟨0,1/2⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart329 : Tree := .split .s band60LowPart330 band60LowPart337
private theorem band60LowPart329_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart329 ⟨⟨11/8,3/2⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart330_ok,band60LowPart337_ok⟩

private def band60LowPart313 : Tree := .split .a band60LowPart314 band60LowPart329
private theorem band60LowPart313_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart313 ⟨⟨5/4,3/2⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart314_ok,band60LowPart329_ok⟩

private def band60LowPart307 : Tree := .split .a band60LowPart308 band60LowPart313
private theorem band60LowPart307_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart307 ⟨⟨1,3/2⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart308_ok,band60LowPart313_ok⟩

private def band60LowPart340 : Tree := centroidTree%
  "67221325 67222293 67223245 67222771 134332109 s a 134331635 134332109 s 134332109 a a 84071 r s s 67221325 67220345 67220837 134330189 s 75197 r 134330189 a s a 67221811 134331157 s 79507"
  "r 134331981 s 134331157 134331361 s a 134331157 134330553 a 82129 r 134330741 134330117 a 87781 r s a s a"
private theorem band60LowPart340_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart340 ⟨⟨1,5/4⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart341 : Tree := centroidTree%
  "134332579 134332579 a 134332579 r 134333047 s 134332579 134333047 s a 134333757 134333123 a s 134332847 134332219 a 134332485 134331843 a s a 134333423 134332773 a 134333089 134332425 a s 134332121 134331465"
  "a 134331759 134331089 a s a s 134331589 134330957 a 134331197 134330551 a s 134330321 134329683 a 134329901 134329249 a s a 134330807 134330145 a 134330757 s 134329825 134329413 s a s"
  "a 107519 r"
private theorem band60LowPart341_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart341 ⟨⟨1,5/4⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart339 : Tree := .split .s band60LowPart340 band60LowPart341
private theorem band60LowPart339_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart339 ⟨⟨1,5/4⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart340_ok,band60LowPart341_ok⟩

private def band60LowPart346 : Tree := centroidTree%
  "67220345 134329209 a 70949 r 134330189 134329791 a 77721 r s"
private theorem band60LowPart346_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart346 ⟨⟨5/4,21/16⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart348 : Tree := centroidTree%
  "134329209 134329191 s"
private theorem band60LowPart348_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart348 ⟨⟨21/16,43/32⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart350 : Tree := centroidTree%
  "67219599 67219723 67219781 s 67219723 67219781 s r 67219693 a s 67219599 67219523 a 67219599 67219523 a r 67219545 67219395 a 67219545 67219395 a r s a 134328713 r 67219719 67219569 a"
  "67219719 67219569 a r 67219593 67219443 a 67219593 67219443 a r s 134328667 67219593 67219443 a 105729 r s r 67219419 67219269 a 67219419 67219269 a r 67219377 s 67219419 67219269 a"
  "105073 r 67219377 s r a s 72499 r"
private theorem band60LowPart350_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart350 ⟨⟨43/32,11/8⟩,⟨1/2,1⟩,⟨5/8,41/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart351 : Tree := centroidTree%
  "67219555 67219431 s 67219555 67219431 s r 67219305 s 79005 r 67219251 67218999 s 79429 r a"
private theorem band60LowPart351_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart351 ⟨⟨43/32,11/8⟩,⟨1/2,1⟩,⟨41/64,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart349 : Tree := .split .s band60LowPart350 band60LowPart351
private theorem band60LowPart349_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart349 ⟨⟨43/32,11/8⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart350_ok,band60LowPart351_ok⟩

private def band60LowPart347 : Tree := .split .a band60LowPart348 band60LowPart349
private theorem band60LowPart347_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart347 ⟨⟨21/16,11/8⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart348_ok,band60LowPart349_ok⟩

private def band60LowPart345 : Tree := .split .a band60LowPart346 band60LowPart347
private theorem band60LowPart345_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart345 ⟨⟨5/4,11/8⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart346_ok,band60LowPart347_ok⟩

private def band60LowPart352 : Tree := centroidTree%
  "134329941 134329327 a 83923 r 134329491 134328863 a 89719 r s 134328713 67219057 67218747 a 67219057 67218747 a r 67218809 67218495 a 134327849 r s 85801 r a 134328233 67218739 a 91707"
  "r s a"
private theorem band60LowPart352_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart352 ⟨⟨5/4,11/8⟩,⟨1/2,1⟩,⟨21/32,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart344 : Tree := .split .s band60LowPart345 band60LowPart352
private theorem band60LowPart344_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart344 ⟨⟨5/4,11/8⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart345_ok,band60LowPart352_ok⟩

private def band60LowPart356 : Tree := centroidTree%
  "67219375 67219227 a 67219375 67219227 a r 67219247 67219097 a 67219247 67219097 a r s 134328325 134328197 s r 67219205 67219077 s 67219205 67219077 s r s 67219163 67219033 s 67219163 67219033"
  "s r 67218903 s a 67218867 67218569 a 67218867 67218569 a r 67218603 67218303 a 67218603 67218303 a r s a 74129 r"
private theorem band60LowPart356_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart356 ⟨⟨11/8,23/16⟩,⟨1/2,1⟩,⟨5/8,41/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart357 : Tree := centroidTree%
  "67218949 67218645 a 67218949 67218645 a r 67218693 67218385 a 67218693 67218385 a r s 80295 r 67218341 67218035 a 67218341 67218035 a r 67218253 s 81205 r a"
private theorem band60LowPart357_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart357 ⟨⟨11/8,23/16⟩,⟨1/2,1⟩,⟨41/64,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart355 : Tree := .split .s band60LowPart356 band60LowPart357
private theorem band60LowPart355_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart355 ⟨⟨11/8,23/16⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart356_ok,band60LowPart357_ok⟩

private def band60LowPart358 : Tree := centroidTree%
  "67218273 67217975 a 67218273 67217975 a r 67218001 67217699 a 67218001 67217699 a r s 74945 r 67217851 67217573 s 75753 r a 67217907 67217297 a 82993 r s"
private theorem band60LowPart358_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart358 ⟨⟨23/16,3/2⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart354 : Tree := .split .a band60LowPart355 band60LowPart358
private theorem band60LowPart354_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart354 ⟨⟨11/8,3/2⟩,⟨1/2,1⟩,⟨5/8,21/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart355_ok,band60LowPart358_ok⟩

private def band60LowPart359 : Tree := centroidTree%
  "67218613 67218359 s 86749 r 67218105 s 67217991 67217469 s a 67217369 67216745 a 89649 r 67216831 67216193 a 95823 r s a"
private theorem band60LowPart359_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart359 ⟨⟨11/8,3/2⟩,⟨1/2,1⟩,⟨21/32,11/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart353 : Tree := .split .s band60LowPart354 band60LowPart359
private theorem band60LowPart353_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart353 ⟨⟨11/8,3/2⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart354_ok,band60LowPart359_ok⟩

private def band60LowPart343 : Tree := .split .a band60LowPart344 band60LowPart353
private theorem band60LowPart343_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart343 ⟨⟨5/4,3/2⟩,⟨1/2,1⟩,⟨5/8,11/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart344_ok,band60LowPart353_ok⟩

private def band60LowPart360 : Tree := centroidTree%
  "134329043 134328401 a 134328941 s 67218891 67218245 a 67218413 67217753 a s a 134328501 134328059 s 67217935 67217259 a 67217831 s a s 67217597 67216947 a 67217089 67216423 a s 67216665 67216135"
  "s a 67216957 67215607 a s a 134331205 r"
private theorem band60LowPart360_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart360 ⟨⟨5/4,3/2⟩,⟨1/2,1⟩,⟨11/16,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart342 : Tree := .split .s band60LowPart343 band60LowPart360
private theorem band60LowPart342_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart342 ⟨⟨5/4,3/2⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart343_ok,band60LowPart360_ok⟩

private def band60LowPart338 : Tree := .split .a band60LowPart339 band60LowPart342
private theorem band60LowPart338_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart338 ⟨⟨1,3/2⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart339_ok,band60LowPart342_ok⟩

private def band60LowPart306 : Tree := .split .r band60LowPart307 band60LowPart338
private theorem band60LowPart306_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart306 ⟨⟨1,3/2⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart307_ok,band60LowPart338_ok⟩

private def band60LowPart290 : Tree := .split .s band60LowPart291 band60LowPart306
private theorem band60LowPart290_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart290 ⟨⟨1,3/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart291_ok,band60LowPart306_ok⟩

private def band60LowPart364 : Tree := centroidTree%
  "67215195"
private theorem band60LowPart364_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart364 ⟨⟨3/2,7/4⟩,⟨0,1⟩,⟨1/2,9/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart368 : Tree := centroidTree%
  "67217307 67216261 0 67216785 67217307 67217101 a 67217307 67217101 a r s 67216785 67216821 0 a 67216821 67216537 a r s a r s a"
private theorem band60LowPart368_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart368 ⟨⟨3/2,13/8⟩,⟨0,1/2⟩,⟨9/16,19/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart369 : Tree := centroidTree%
  "0 67217823 67217935 67217647 a 67217935 67217647 a r s 67217653 67217369 a 67217653 67217369 a r 67217359 67217071 a 67217359 67217071 a r s a r 0 67217651 67217359 a 67217651"
  "67217359 a r 67217539 s r 0 67217239 67216949 s r a s 0 67217083 67216797 a 67217083 67216797 a r 67216955 s r 0 67216685 67216379 s r a 0 67216657"
  "67216073 a r s a"
private theorem band60LowPart369_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart369 ⟨⟨3/2,13/8⟩,⟨0,1/2⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart367 : Tree := .split .s band60LowPart368 band60LowPart369
private theorem band60LowPart367_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart367 ⟨⟨3/2,13/8⟩,⟨0,1/2⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart368_ok,band60LowPart369_ok⟩

private def band60LowPart370 : Tree := centroidTree%
  "67216261 0 67216571 0 a 67216571 67216293 a r 67216427 s r 0 67216183 67215863 s r a s 0 67215731 67215955 s r 0 67215731 67215403 s r a 0 67215627"
  "67215067 a r s a 0 67216113 67215541 a r 0 67215487 67214899 a r s 0 67214969 67214395 a r 67214669 s a s"
private theorem band60LowPart370_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart370 ⟨⟨13/8,7/4⟩,⟨0,1/2⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart366 : Tree := .split .a band60LowPart367 band60LowPart370
private theorem band60LowPart366_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart366 ⟨⟨3/2,7/4⟩,⟨0,1/2⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart367_ok,band60LowPart370_ok⟩

private def band60LowPart373 : Tree := centroidTree%
  "67217307 67216261 67216785 67217307 67217101 a 134326171 r 67216821 67216537 a 134325855 r a s 50085 r s a"
private theorem band60LowPart373_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart373 ⟨⟨3/2,13/8⟩,⟨1/2,1⟩,⟨9/16,19/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart374 : Tree := centroidTree%
  "67217823 67217935 67217647 a 134326969 r s 67217653 67217369 a 134326685 r 67217359 67217071 a 67217359 67217071 a r s a 59993 r 67217651 67217359 a 67217651 67217359 a r 67217539 s"
  "68513 r 67217239 67216949 s 69273 r a s 67217083 67216797 a 67217083 67216797 a r 67216955 s 60653 r 67216685 67216379 s 61307 r a 67216657 67216073 a 70801 r s"
  "a"
private theorem band60LowPart374_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart374 ⟨⟨3/2,13/8⟩,⟨1/2,1⟩,⟨19/32,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart372 : Tree := .split .s band60LowPart373 band60LowPart374
private theorem band60LowPart372_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart372 ⟨⟨3/2,13/8⟩,⟨1/2,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart373_ok,band60LowPart374_ok⟩

private def band60LowPart375 : Tree := centroidTree%
  "67216261 67216571 67216293 a 134325605 r 67216427 s 50627 r 67216183 67215863 s 51163 r a s 67215731 67215955 s 0 r 67215731 67215403 s 0 r a 67215627 67215067 a 0"
  "r s a 67216113 67215541 a 62661 r 67215487 67214899 a 72353 r s 67214969 67214395 a 64019 r 67214669 s a s"
private theorem band60LowPart375_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart375 ⟨⟨13/8,7/4⟩,⟨1/2,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart371 : Tree := .split .a band60LowPart372 band60LowPart375
private theorem band60LowPart371_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart371 ⟨⟨3/2,7/4⟩,⟨1/2,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart372_ok,band60LowPart375_ok⟩

private def band60LowPart365 : Tree := .split .r band60LowPart366 band60LowPart371
private theorem band60LowPart365_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart365 ⟨⟨3/2,7/4⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart366_ok,band60LowPart371_ok⟩

private def band60LowPart363 : Tree := .split .s band60LowPart364 band60LowPart365
private theorem band60LowPart363_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart363 ⟨⟨3/2,7/4⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart364_ok,band60LowPart365_ok⟩

private def band60LowPart378 : Tree := centroidTree%
  "67213009 67214111 67215195 0 67214657 67215001 s r a 0 67214657 67214463 s r 67214291 a a s 67214111 67215195 67214657 67215001 s 0 r a 67214657 67214463 s 0 r 67214291"
  "a a s r s"
private theorem band60LowPart378_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart378 ⟨⟨7/4,15/8⟩,⟨0,1⟩,⟨1/2,9/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart379 : Tree := centroidTree%
  "67213009 67214111 0 67213563 67213607 s r a 0 67213759 67213225 a r s 0 67213469 67212951 a r 0 67212691 67212157 a r s a 67214111 67213563 67213607 s 0 r"
  "a 67213759 67213225 a 0 r s 67213469 67212951 a 0 r 67212691 67212157 a 0 r s a r s"
private theorem band60LowPart379_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart379 ⟨⟨15/8,2⟩,⟨0,1⟩,⟨1/2,9/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart377 : Tree := .split .a band60LowPart378 band60LowPart379
private theorem band60LowPart377_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart377 ⟨⟨7/4,2⟩,⟨0,1⟩,⟨1/2,9/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart378_ok,band60LowPart379_ok⟩

private def band60LowPart381 : Tree := centroidTree%
  "0 67215195 67214853 s r 67214509 s 67214651 67213949 s a 0 67214105 67213557 a r 0 67213387 67212825 a r s a 67214173 67213495 s 67213029 a s 0 67213011 67212461"
  "a r 67212617 s 67212263 67211495 s a 67211879 0 a s a"
private theorem band60LowPart381_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart381 ⟨⟨7/4,2⟩,⟨0,1/2⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart382 : Tree := centroidTree%
  "67215195 67214853 s 0 r 67214509 s 67214651 67213949 s a 67214105 67213557 a 0 r 67213387 67212825 a 0 r s a 67214173 67213495 s 67213029 a s 67213011 67212461 a"
  "0 r 67212617 s 67212263 67211495 s a 67211879 67210725 a s a"
private theorem band60LowPart382_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart382 ⟨⟨7/4,2⟩,⟨1/2,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart380 : Tree := .split .r band60LowPart381 band60LowPart382
private theorem band60LowPart380_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart380 ⟨⟨7/4,2⟩,⟨0,1⟩,⟨9/16,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart381_ok,band60LowPart382_ok⟩

private def band60LowPart376 : Tree := .split .s band60LowPart377 band60LowPart380
private theorem band60LowPart376_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart376 ⟨⟨7/4,2⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart377_ok,band60LowPart380_ok⟩

private def band60LowPart362 : Tree := .split .a band60LowPart363 band60LowPart376
private theorem band60LowPart362_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart362 ⟨⟨3/2,2⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart363_ok,band60LowPart376_ok⟩

private def band60LowPart384 : Tree := centroidTree%
  "0 67217255 67216657 a r 0 67216687 67216075 a r s 0 67216059 67215461 a r 0 67215463 67214849 a r s a 0 67216121 67215493 a r 67215923 s 67215235 a"
  "s 67215217 67214599 s 67213981 s 67214021 0 s a a 67215365 67214057 a 0 0 a s 0 0 a 0 s a s 67212817 0 a 0 s 0 a"
  "0 0 a s a"
private theorem band60LowPart384_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart384 ⟨⟨3/2,2⟩,⟨0,1/2⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart385 : Tree := centroidTree%
  "67217255 67216657 a 77449 r 67216687 67216075 a 84841 r s 67216059 67215461 a 79137 r 67215463 67214849 a 86699 r s a 67216121 67215493 a 91617 r 67215923 s 67215235 a"
  "s 67215217 67214599 s 67213981 s 67214021 67212725 s a a 67215365 67214057 a 67214247 67212881 a s 67212745 67211429 a 67212299 s a s 67212817 67211611 a 67211461 67210195 a s"
  "67210401 67209189 a 67209701 s a 67210891 67209571 s 67208261 a s a"
private theorem band60LowPart385_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart385 ⟨⟨3/2,2⟩,⟨1/2,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart383 : Tree := .split .r band60LowPart384 band60LowPart385
private theorem band60LowPart383_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart383 ⟨⟨3/2,2⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart384_ok,band60LowPart385_ok⟩

private def band60LowPart361 : Tree := .split .s band60LowPart362 band60LowPart383
private theorem band60LowPart361_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart361 ⟨⟨3/2,2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart362_ok,band60LowPart383_ok⟩

private def band60LowPart289 : Tree := .split .a band60LowPart290 band60LowPart361
private theorem band60LowPart289_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart289 ⟨⟨1,2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart290_ok,band60LowPart361_ok⟩

private def band60LowPart388 : Tree := centroidTree%
  "0 134332755 134332077 a r 0 134332421 134331729 a r s 134332421 134332093 s s 0 134331397 134330711 a r 134331375 s 1 s a 1 1 a 1 1 a s"
  "s 1 1 a 1 1 a s 1 1 a 0 0 a s s a 1 67217361 a 1 0 a s 67215959 0 a 0 s a 0 0"
  "a s a 0 0 a 0 s 0 a a"
private theorem band60LowPart388_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart388 ⟨⟨1,2⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart389 : Tree := centroidTree%
  "134332755 134332077 a 134332421 134331729 a s 134331397 134330711 a 134331375 s a 134332421 134332093 s 134331019 134330663 s a s 134330373 134329989 s 134329605 s 134329001 134328589 s 134328175 s a"
  "a 134334761 r 134327617 67217361 a 67217871 107557 a s 67215959 105685 a 106095 104627 a s a a 134333591 134328005 a s 104265 102841 a 67212835 s 102885 s 67211097 99829"
  "s a 67208249 0 a 0 s a a 134326911 r"
private theorem band60LowPart389_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart389 ⟨⟨1,2⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart387 : Tree := .split .r band60LowPart388 band60LowPart389
private theorem band60LowPart387_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart387 ⟨⟨1,2⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart388_ok,band60LowPart389_ok⟩

private def band60LowPart390 : Tree := centroidTree%
  "1 0 a 134331159 r 0 134330529 r s 0 134328069 r 109599 s a 0 134329899 r 0 134329269 r s 108859 a s 107183 103973 a 105477 102037 a s"
  "a 100717 97427 a 100357 s 95953 a a"
private theorem band60LowPart390_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart390 ⟨⟨1,2⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart386 : Tree := .split .s band60LowPart387 band60LowPart390
private theorem band60LowPart386_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart386 ⟨⟨1,2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart387_ok,band60LowPart390_ok⟩

private def band60LowPart288 : Tree := .split .s band60LowPart289 band60LowPart386
private theorem band60LowPart288_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart288 ⟨⟨1,2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart289_ok,band60LowPart386_ok⟩

private def band60LowPart2 : Tree := .split .a band60LowPart3 band60LowPart288
private theorem band60LowPart2_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart2 ⟨⟨0,2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart3_ok,band60LowPart288_ok⟩

private def band60LowPart0 : Tree := .split .s band60LowPart1 band60LowPart2
private theorem band60LowPart0_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart0 ⟨⟨0,2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart1_ok,band60LowPart2_ok⟩

private def band60LowPart394 : Tree := centroidTree%
  "79177"
private theorem band60LowPart394_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart394 ⟨⟨2,3⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart397 : Tree := centroidTree%
  "67200619"
private theorem band60LowPart397_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart397 ⟨⟨2,5/2⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart399 : Tree := centroidTree%
  "67210737"
private theorem band60LowPart399_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart399 ⟨⟨2,9/4⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart400 : Tree := centroidTree%
  "67205909 67208375 67209569 67210737 0 67210155 67210097 s r a 0 67210093 67209613 a r a s 67209569 67210737 67210155 67210097 s 0 r a 67210093 67209613 a 0 r a s"
  "r s 67208375 0 67209569 67208975 67209159 s a 0 0 a s 67208975 0 s 0 s 0 a a r 67209569 67208975 67209159 s a 67209135 67208655 a s 67208975"
  "67208687 s 67208735 a 67208175 67207695 a s a 0 r r s a s"
private theorem band60LowPart400_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart400 ⟨⟨9/4,5/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart398 : Tree := .split .a band60LowPart399 band60LowPart400
private theorem band60LowPart398_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart398 ⟨⟨2,5/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart399_ok,band60LowPart400_ok⟩

private def band60LowPart396 : Tree := .split .s band60LowPart397 band60LowPart398
private theorem band60LowPart396_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart396 ⟨⟨2,5/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart397_ok,band60LowPart398_ok⟩

private def band60LowPart402 : Tree := centroidTree%
  "67200619"
private theorem band60LowPart402_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart402 ⟨⟨5/2,3⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart405 : Tree := centroidTree%
  "67205909"
private theorem band60LowPart405_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart405 ⟨⟨5/2,11/4⟩,⟨0,1⟩,⟨3/8,7/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart407 : Tree := centroidTree%
  "0 67208375 67207155 0 0 a s a 0 0 a 0 s 0 a s r 67207155 0 s 0 0 0 a r 0 s a 0 0 a s"
  "a"
private theorem band60LowPart407_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart407 ⟨⟨5/2,11/4⟩,⟨0,1/2⟩,⟨7/16,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart408 : Tree := centroidTree%
  "67208375 67207155 67207769 67207883 s 67207769 67207423 s a s a 67208269 67207805 a 67207339 67206873 a a 67207549 67206589 a s s 67207155 67207525 67206965 s 67207073 a s 67207155 67206535"
  "67206753 s a 67206623 67206171 a s a 67206407 67205941 a 67205629 s 67205805 67204667 s a s a 0 r"
private theorem band60LowPart408_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart408 ⟨⟨5/2,11/4⟩,⟨1/2,1⟩,⟨7/16,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart406 : Tree := .split .r band60LowPart407 band60LowPart408
private theorem band60LowPart406_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart406 ⟨⟨5/2,11/4⟩,⟨0,1⟩,⟨7/16,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart407_ok,band60LowPart408_ok⟩

private def band60LowPart404 : Tree := .split .s band60LowPart405 band60LowPart406
private theorem band60LowPart404_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart404 ⟨⟨5/2,11/4⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart405_ok,band60LowPart406_ok⟩

private def band60LowPart410 : Tree := centroidTree%
  "67205909 67203329 67204635 0 s 67204635 0 s a 67204635 67205275 67205615 67205401 a s 67205275 67205345 s a 67205275 67204915 s 67204973 67204761 a 67204485 s a a 0 r 0"
  "r s r s a"
private theorem band60LowPart410_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart410 ⟨⟨11/4,3⟩,⟨0,1⟩,⟨3/8,7/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart411 : Tree := centroidTree%
  "0 0 a 0 s 0 a 67206535 67206309 s 67206463 67205865 s a 67205719 67205267 a s 67206025 67205421 s 67205589 67204975 s a 67204815 67204363 a s a 67204873 67203703"
  "s 67203941 67202741 s a s 67205153 67204715 a 67204277 67203841 a a 67204237 67203333 a s 67203007 67202071 a s a 0 r r"
private theorem band60LowPart411_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart411 ⟨⟨11/4,3⟩,⟨0,1⟩,⟨7/16,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart409 : Tree := .split .s band60LowPart410 band60LowPart411
private theorem band60LowPart409_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart409 ⟨⟨11/4,3⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart410_ok,band60LowPart411_ok⟩

private def band60LowPart403 : Tree := .split .a band60LowPart404 band60LowPart409
private theorem band60LowPart403_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart403 ⟨⟨5/2,3⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart404_ok,band60LowPart409_ok⟩

private def band60LowPart401 : Tree := .split .s band60LowPart402 band60LowPart403
private theorem band60LowPart401_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart401 ⟨⟨5/2,3⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart402_ok,band60LowPart403_ok⟩

private def band60LowPart395 : Tree := .split .a band60LowPart396 band60LowPart401
private theorem band60LowPart395_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart395 ⟨⟨2,3⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart396_ok,band60LowPart401_ok⟩

private def band60LowPart393 : Tree := .split .s band60LowPart394 band60LowPart395
private theorem band60LowPart393_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart393 ⟨⟨2,3⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart394_ok,band60LowPart395_ok⟩

private def band60LowPart413 : Tree := centroidTree%
  "67188041"
private theorem band60LowPart413_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart413 ⟨⟨3,4⟩,⟨0,1⟩,⟨0,1/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart416 : Tree := centroidTree%
  "67200619"
private theorem band60LowPart416_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart416 ⟨⟨3,7/2⟩,⟨0,1⟩,⟨1/4,3/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart418 : Tree := centroidTree%
  "67203329 0 0 a s 67203329 0 s 67201991 0 s 0 s a a 0 0 a s 0 0 a 0 s 0 s 0 0 a 0 s 0"
  "s a a"
private theorem band60LowPart418_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart418 ⟨⟨3,7/2⟩,⟨0,1/2⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart419 : Tree := centroidTree%
  "67203329 0 a 67204635 0 s 67203985 0 0 a s 0 s a 67203985 0 s 0 a 0 s a 0 0 a 0 s 0 a a 0 r"
  "s 67203403 67202965 a 67202429 s 0 s 67202527 0 a 0 s 0 s a 67201973 0 s 0 a 0 s a s 0 0 0 a 0 s 0"
  "a s a 0 r 0 r"
private theorem band60LowPart419_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart419 ⟨⟨3,7/2⟩,⟨1/2,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart417 : Tree := .split .r band60LowPart418 band60LowPart419
private theorem band60LowPart417_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart417 ⟨⟨3,7/2⟩,⟨0,1⟩,⟨3/8,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart418_ok,band60LowPart419_ok⟩

private def band60LowPart415 : Tree := .split .s band60LowPart416 band60LowPart417
private theorem band60LowPart415_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart415 ⟨⟨3,7/2⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart416_ok,band60LowPart417_ok⟩

private def band60LowPart420 : Tree := centroidTree%
  "67194733 67197761 67200619 0 0 a 0 r a 0 0 r 0 0 r a a s s 0 0 r 0 0 r s 0 0 r 67194325 s s"
  "0 0 r 0 0 r s 0 0 r 67192449 s s a 0 0 r 0 0 r s 0 0 r 67190569 s s 0 0 r 0 0"
  "r s 67192103 67188687 s s a a s"
private theorem band60LowPart420_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart420 ⟨⟨7/2,4⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart414 : Tree := .split .a band60LowPart415 band60LowPart420
private theorem band60LowPart414_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart414 ⟨⟨3,4⟩,⟨0,1⟩,⟨1/4,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart415_ok,band60LowPart420_ok⟩

private def band60LowPart412 : Tree := .split .s band60LowPart413 band60LowPart414
private theorem band60LowPart412_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart412 ⟨⟨3,4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart413_ok,band60LowPart414_ok⟩

private def band60LowPart392 : Tree := .split .a band60LowPart393 band60LowPart412
private theorem band60LowPart392_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart392 ⟨⟨2,4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart393_ok,band60LowPart412_ok⟩

private def band60LowPart427 : Tree := centroidTree%
  "67211883 67213009 0 67212449 67212323 s r a 0 67212229 67211723 a r a s 0 67212431 67211911 a r 67211967 s 0 67211389 67210869 a r 67210901 s a s 0"
  "67211883 67211313 67211153 s a 67211217 67210709 a s 67211103 67210611 a 67210203 0 a s a 67210691 0 s 67209649 0 s a s r a 67211169 0 a 0 0"
  "a s 0 0 a 0 s a s"
private theorem band60LowPart427_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart427 ⟨⟨2,9/4⟩,⟨0,1/2⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart428 : Tree := centroidTree%
  "0 67210117 67209623 a r 67209527 s 0 0 0 a r 0 s a 0 0 a s 0 0 a 0 s a 0 0 a s"
private theorem band60LowPart428_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart428 ⟨⟨9/4,5/2⟩,⟨0,1/2⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart426 : Tree := .split .a band60LowPart427 band60LowPart428
private theorem band60LowPart426_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart426 ⟨⟨2,5/2⟩,⟨0,1/2⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart427_ok,band60LowPart428_ok⟩

private def band60LowPart430 : Tree := centroidTree%
  "67211883 67213009 67212449 67212323 s 0 r a 67212229 67211723 a 0 r a s 67212431 67211911 a 0 r 67211967 s 67211389 67210869 a 0 r 67210901 s a s 67211883"
  "67211313 67211153 s 0 r a 67211217 67210709 a 0 r s 67211103 67210611 a 0 r 67210203 67209695 a 0 r s a 67210691 67209831 s 67209649 67208759 s a s"
  "a 67211169 67210071 a 67209569 67208411 a s 67208969 67207867 a 67207993 s a s"
private theorem band60LowPart430_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart430 ⟨⟨2,9/4⟩,⟨1/2,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart431 : Tree := centroidTree%
  "67210117 67209623 a 0 r 67209527 s 67209129 67208635 a 0 r 67208513 s a 67208605 67207561 a s 67208479 67207497 s 67207493 67206479 s a 67206513 67205465 a s a 67206763"
  "67205655 a 67205681 s 67205285 67203359 s a s"
private theorem band60LowPart431_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart431 ⟨⟨9/4,5/2⟩,⟨1/2,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart429 : Tree := .split .a band60LowPart430 band60LowPart431
private theorem band60LowPart429_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart429 ⟨⟨2,5/2⟩,⟨1/2,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart430_ok,band60LowPart431_ok⟩

private def band60LowPart425 : Tree := .split .r band60LowPart426 band60LowPart429
private theorem band60LowPart425_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart425 ⟨⟨2,5/2⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart426_ok,band60LowPart429_ok⟩

private def band60LowPart432 : Tree := centroidTree%
  "0 0 a 0 s 0 a 67208733 67207173 s 67205611 s 67206311 67202949 s a 67203877 67201433 a 67200271 88719 a s a r"
private theorem band60LowPart432_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart432 ⟨⟨2,5/2⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart424 : Tree := .split .s band60LowPart425 band60LowPart432
private theorem band60LowPart424_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart424 ⟨⟨2,5/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart425_ok,band60LowPart432_ok⟩

private def band60LowPart433 : Tree := centroidTree%
  "0 0 a 0 s 0 s 0 a 67206503 67205513 a 67204413 67203361 a s 67204521 67203529 a 67203031 s a 67203077 67200861 a s 67202535 67201541 a 67200933 s 67201247"
  "67198829 s a 67198639 67196411 a s a 67198981 67196519 a 67196617 s 67195689 67191263 s a s r"
private theorem band60LowPart433_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart433 ⟨⟨5/2,3⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart423 : Tree := .split .a band60LowPart424 band60LowPart433
private theorem band60LowPart423_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart423 ⟨⟨2,3⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart424_ok,band60LowPart433_ok⟩

private def band60LowPart434 : Tree := centroidTree%
  "93627 90721 a 92351 s 0 s 67198469 0 s a 0 0 a 0 s a"
private theorem band60LowPart434_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart434 ⟨⟨2,3⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart422 : Tree := .split .s band60LowPart423 band60LowPart434
private theorem band60LowPart422_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart422 ⟨⟨2,3⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart423_ok,band60LowPart434_ok⟩

private def band60LowPart435 : Tree := centroidTree%
  "0 0 a 0 s 0 a 67199263 0 s 0 s 67197273 0 s 0 s a 0 0 a 0 s a 0 s 0 0 a 0 s a"
  "0 r r 0 0 a s"
private theorem band60LowPart435_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart435 ⟨⟨3,4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band60LowPart421 : Tree := .split .a band60LowPart422 band60LowPart435
private theorem band60LowPart421_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart421 ⟨⟨2,4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart422_ok,band60LowPart435_ok⟩

private def band60LowPart391 : Tree := .split .s band60LowPart392 band60LowPart421
private theorem band60LowPart391_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowPart391 ⟨⟨2,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart392_ok,band60LowPart421_ok⟩

def band60LowTree : Tree := .split .a band60LowPart0 band60LowPart391
private theorem band60LowTree_ok : accepts sharedFloor WideLog.register (1/16) band60Low band60LowTree ⟨⟨0,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band60LowPart0_ok,band60LowPart391_ok⟩

theorem band60Low_checked : check sharedFloor WideLog.register (1/16) band60Low band60LowTree band60Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band60LowTree_ok⟩

def band60Atlas : Atlas := .split 4 band60High band60HighTree (.low band60Low band60LowTree)

theorem band60_valid : band60Atlas.ValidWith (check sharedFloor WideLog.register) band60Range 1 := by
  exact ⟨by decide +kernel,by decide +kernel,band60High_checked,by decide +kernel,band60Low_checked⟩

end Borcea.FiniteExclusions.CriticalCover
