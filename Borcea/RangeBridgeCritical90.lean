import Borcea.CentroidCriticalUniformBridge

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def range90to99Range : Range := ⟨90,99,52,7/2,22500/10000⟩
def range90to99High : Band := ⟨89,98,10342/10000,44996/10000⟩

private def range90to99HighPart1 : Tree := centroidTree%
  "101873"
private theorem range90to99HighPart1_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart4 : Tree := centroidTree%
  "118057"
private theorem range90to99HighPart4_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart7 : Tree := centroidTree%
  "124863"
private theorem range90to99HighPart7_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart9 : Tree := centroidTree%
  "2"
private theorem range90to99HighPart9_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart12 : Tree := centroidTree%
  "2 2 6 2 0 0 2 2 2 134345249 a s s 2 6 134345031 s a 6 134345023 a s 134345137 134345007 a 134345121 134344991 a s s a r"
  "r a 134344823 r s a 0 r s"
private theorem range90to99HighPart12_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart17 : Tree := centroidTree%
  "125669 126467 126069 0 0 126269 134344195 134344195 a s 134343997 134343997 a 134344195 134344069 a s a r r s a s"
private theorem range90to99HighPart17_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart17 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart18 : Tree := centroidTree%
  "0 125669 125267 125469 134343397 s s a 125267 0 a 0 0 a s a 125869 0 134343797 134343797 a r s 134343991 s 134343763 0 s a 0 a s"
  "r"
private theorem range90to99HighPart18_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart18 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart16 : Tree := .split .a range90to99HighPart17 range90to99HighPart18
private theorem range90to99HighPart16_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart16 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart17_ok,range90to99HighPart18_ok⟩

private def range90to99HighPart19 : Tree := centroidTree%
  "134344195"
private theorem range90to99HighPart19_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart19 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart15 : Tree := .split .r range90to99HighPart16 range90to99HighPart19
private theorem range90to99HighPart15_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart15 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart16_ok,range90to99HighPart19_ok⟩

private def range90to99HighPart20 : Tree := centroidTree%
  "113847"
private theorem range90to99HighPart20_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart20 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart14 : Tree := .split .r range90to99HighPart15 range90to99HighPart20
private theorem range90to99HighPart14_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart15_ok,range90to99HighPart20_ok⟩

private def range90to99HighPart25 : Tree := centroidTree%
  "0"
private theorem range90to99HighPart25_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart25 ⟨⟨21/64,49/128⟩,⟨0,1/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart28 : Tree := centroidTree%
  "0 6 2 6 134344591 s a s 126567 134344393 s 134344393 a 134344591 134344567 a s a 6 134344787 a 134344925 134344795 a s 134344681 134344549 a 134344663 134344531 a s"
  "a s r"
private theorem range90to99HighPart28_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart28 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart29 : Tree := centroidTree%
  "0 134344393 134344319 a r 0 134344433 134344299 a r s 0 134344415 134344281 a r 134344431 s s 134344221 134344201 s 134344181 s a"
private theorem range90to99HighPart29_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart29 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart27 : Tree := .split .a range90to99HighPart28 range90to99HighPart29
private theorem range90to99HighPart27_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart27 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart28_ok,range90to99HighPart29_ok⟩

private def range90to99HighPart30 : Tree := centroidTree%
  "0 134344909 134344777 a 134344893 134344761 a s 134344645 134344513 a 134344661 s a 134344875 134344743 a 134344859 134344727 a s 134344643 a s r 134344413 0 a 134344375 0 a s"
  "a"
private theorem range90to99HighPart30_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart30 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart26 : Tree := .split .s range90to99HighPart27 range90to99HighPart30
private theorem range90to99HighPart26_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart26 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart27_ok,range90to99HighPart30_ok⟩

private def range90to99HighPart24 : Tree := .split .r range90to99HighPart25 range90to99HighPart26
private theorem range90to99HighPart24_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart24 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart25_ok,range90to99HighPart26_ok⟩

private def range90to99HighPart31 : Tree := centroidTree%
  "0 134343949 0 a r 0 s 0 a 0 s"
private theorem range90to99HighPart31_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart31 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart23 : Tree := .split .a range90to99HighPart24 range90to99HighPart31
private theorem range90to99HighPart23_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart23 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart24_ok,range90to99HighPart31_ok⟩

private def range90to99HighPart32 : Tree := centroidTree%
  "134344873"
private theorem range90to99HighPart32_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart32 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart22 : Tree := .split .r range90to99HighPart23 range90to99HighPart32
private theorem range90to99HighPart22_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart22 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart23_ok,range90to99HighPart32_ok⟩

private def range90to99HighPart33 : Tree := centroidTree%
  "113775"
private theorem range90to99HighPart33_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart33 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart21 : Tree := .split .r range90to99HighPart22 range90to99HighPart33
private theorem range90to99HighPart21_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart21 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart22_ok,range90to99HighPart33_ok⟩

private def range90to99HighPart13 : Tree := .split .s range90to99HighPart14 range90to99HighPart21
private theorem range90to99HighPart13_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart14_ok,range90to99HighPart21_ok⟩

private def range90to99HighPart11 : Tree := .split .a range90to99HighPart12 range90to99HighPart13
private theorem range90to99HighPart11_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart12_ok,range90to99HighPart13_ok⟩

private def range90to99HighPart39 : Tree := centroidTree%
  "2 2 2 2 0 2 0 2 134345535 a r s r a s a s"
private theorem range90to99HighPart39_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart39 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart41 : Tree := centroidTree%
  "0"
private theorem range90to99HighPart41_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart41 ⟨⟨35/128,21/64⟩,⟨0,1/8⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart43 : Tree := centroidTree%
  "6 2 2 2 134345389 a 134345413 134345413 a s s a 134345345 134345235 a 134345349 134345219 a s 134345335 134345205 a 134345319 134345191 a s s 134345105 134344975 a 134345089 134344959"
  "a s 134345105 134345091 s s a a r"
private theorem range90to99HighPart43_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart43 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart45 : Tree := centroidTree%
  "6 0 2 134345463 a r s 0 134345497 134345485 a r 0 134345517 134345507 a r s s 0 134345435 134345435 a r 0 134345459 134345421 a r s 0 134345481"
  "134345407 a r 0 134345503 134345393 a r s s a"
private theorem range90to99HighPart45_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart45 ⟨⟨35/128,77/256⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart46 : Tree := centroidTree%
  "0 134345305 134345175 a r 134345321 s 134345307 s 134345075 a"
private theorem range90to99HighPart46_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart46 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart44 : Tree := .split .a range90to99HighPart45 range90to99HighPart46
private theorem range90to99HighPart44_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart44 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart45_ok,range90to99HighPart46_ok⟩

private def range90to99HighPart42 : Tree := .split .s range90to99HighPart43 range90to99HighPart44
private theorem range90to99HighPart42_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart42 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart43_ok,range90to99HighPart44_ok⟩

private def range90to99HighPart40 : Tree := .split .r range90to99HighPart41 range90to99HighPart42
private theorem range90to99HighPart40_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart40 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart41_ok,range90to99HighPart42_ok⟩

private def range90to99HighPart38 : Tree := .split .a range90to99HighPart39 range90to99HighPart40
private theorem range90to99HighPart38_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart38 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart39_ok,range90to99HighPart40_ok⟩

private def range90to99HighPart47 : Tree := centroidTree%
  "134344791"
private theorem range90to99HighPart47_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart47 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart37 : Tree := .split .r range90to99HighPart38 range90to99HighPart47
private theorem range90to99HighPart37_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart37 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart38_ok,range90to99HighPart47_ok⟩

private def range90to99HighPart48 : Tree := centroidTree%
  "0"
private theorem range90to99HighPart48_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart48 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart36 : Tree := .split .r range90to99HighPart37 range90to99HighPart48
private theorem range90to99HighPart36_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart36 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart37_ok,range90to99HighPart48_ok⟩

private def range90to99HighPart53 : Tree := centroidTree%
  "2 0 2 1045401 a r 0 783419 1045429 a r s s"
private theorem range90to99HighPart53_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart53 ⟨⟨7/32,63/256⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart54 : Tree := centroidTree%
  "0 0 135787439 135787455 135787471 s 1307369 1569529 a 1307385 135787275 a s s s 2 134345555 a 1962779 134345573 a s 1962797 134345593 a 136180541 134345613 a s s 136180559 134345633"
  "a 136574157 s 136574175 134345957 s s s a r r"
private theorem range90to99HighPart54_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart54 ⟨⟨63/256,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart52 : Tree := .split .a range90to99HighPart53 range90to99HighPart54
private theorem range90to99HighPart52_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart52 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart53_ok,range90to99HighPart54_ok⟩

private def range90to99HighPart55 : Tree := centroidTree%
  "0 0 134345537 134345529 a r 0 134345559 134345549 a r s 134345765 134345753 s s 134345537 134345509 s a 134345277 134345013 a 134345249 0 a s a 134345739 134345483 a 134345715"
  "0 a s 0 a s r"
private theorem range90to99HighPart55_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart55 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart51 : Tree := .split .a range90to99HighPart52 range90to99HighPart55
private theorem range90to99HighPart51_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart51 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart52_ok,range90to99HighPart55_ok⟩

private def range90to99HighPart56 : Tree := centroidTree%
  "126997 134344725 a"
private theorem range90to99HighPart56_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart56 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart50 : Tree := .split .r range90to99HighPart51 range90to99HighPart56
private theorem range90to99HighPart50_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart50 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart51_ok,range90to99HighPart56_ok⟩

private def range90to99HighPart57 : Tree := centroidTree%
  "0"
private theorem range90to99HighPart57_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart57 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart49 : Tree := .split .r range90to99HighPart50 range90to99HighPart57
private theorem range90to99HighPart49_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart49 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart50_ok,range90to99HighPart57_ok⟩

private def range90to99HighPart35 : Tree := .split .s range90to99HighPart36 range90to99HighPart49
private theorem range90to99HighPart35_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart35 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart36_ok,range90to99HighPart49_ok⟩

private def range90to99HighPart59 : Tree := centroidTree%
  "134344875 134344843 s 134344809 s 134344609 0 s a 0 0 0 a r 0 s 0 s a 134344791 r 0 134344003 r 0 134343921 r s a 113681 r"
private theorem range90to99HighPart59_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart59 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart60 : Tree := centroidTree%
  "0 0 a 134344725 134344691 134344187 a s 134343841 134343611 134343015 a s a r 113609 r"
private theorem range90to99HighPart60_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart60 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart58 : Tree := .split .s range90to99HighPart59 range90to99HighPart60
private theorem range90to99HighPart58_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart58 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart59_ok,range90to99HighPart60_ok⟩

private def range90to99HighPart34 : Tree := .split .a range90to99HighPart35 range90to99HighPart58
private theorem range90to99HighPart34_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart34 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart35_ok,range90to99HighPart58_ok⟩

private def range90to99HighPart10 : Tree := .split .s range90to99HighPart11 range90to99HighPart34
private theorem range90to99HighPart10_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart11_ok,range90to99HighPart34_ok⟩

private def range90to99HighPart8 : Tree := .split .a range90to99HighPart9 range90to99HighPart10
private theorem range90to99HighPart8_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart9_ok,range90to99HighPart10_ok⟩

private def range90to99HighPart6 : Tree := .split .s range90to99HighPart7 range90to99HighPart8
private theorem range90to99HighPart6_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart7_ok,range90to99HighPart8_ok⟩

private def range90to99HighPart64 : Tree := centroidTree%
  "121543"
private theorem range90to99HighPart64_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart64 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart66 : Tree := centroidTree%
  "123223 124049 124457 0 s 134342591 r 0 134342591 r a s 0 134341777 r 0 134342287 r s a 113921 r s"
private theorem range90to99HighPart66_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart66 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart67 : Tree := centroidTree%
  "122389 0 134340951 r s 0 134340117 r 0 134340311 r s a 0 134341297 r 0 134341159 r s 0 134340151 r 0 134339991 r s a s 114013 r"
private theorem range90to99HighPart67_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart67 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart65 : Tree := .split .a range90to99HighPart66 range90to99HighPart67
private theorem range90to99HighPart65_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart65 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart66_ok,range90to99HighPart67_ok⟩

private def range90to99HighPart63 : Tree := .split .s range90to99HighPart64 range90to99HighPart65
private theorem range90to99HighPart63_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart63 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart64_ok,range90to99HighPart65_ok⟩

private def range90to99HighPart70 : Tree := centroidTree%
  "119823 120689 0 134339271 r s 0 134338417 r 0 134338377 r s a s 0 134339335 r 0 134339153 r s 120443 a 121243 120035 a s s"
private theorem range90to99HighPart70_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart70 ⟨⟨21/32,49/64⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart71 : Tree := centroidTree%
  "118945 0 134337551 r s 118945 118799 s a 119711 118547 a s 119255 118047 a 118801 117545 a s s"
private theorem range90to99HighPart71_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart71 ⟨⟨49/64,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart69 : Tree := .split .a range90to99HighPart70 range90to99HighPart71
private theorem range90to99HighPart69_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart69 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart70_ok,range90to99HighPart71_ok⟩

private def range90to99HighPart72 : Tree := centroidTree%
  "114179"
private theorem range90to99HighPart72_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart72 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart68 : Tree := .split .r range90to99HighPart69 range90to99HighPart72
private theorem range90to99HighPart68_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart68 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart69_ok,range90to99HighPart72_ok⟩

private def range90to99HighPart62 : Tree := .split .a range90to99HighPart63 range90to99HighPart68
private theorem range90to99HighPart62_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart62 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart63_ok,range90to99HighPart68_ok⟩

private def range90to99HighPart76 : Tree := centroidTree%
  "0 134343273 r 0 134343175 r s 0 134343075 r 0 134342977 r s s 0 134342169 r 0 134342051 r s 0 134341933 r 0 134341813 r s s a 113847"
  "r"
private theorem range90to99HighPart76_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart76 ⟨⟨7/16,35/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart77 : Tree := centroidTree%
  "0 134341019 r 0 134340881 r s 134339831 121943 s a 134340741 134340603 s 121781 a s 113847 r"
private theorem range90to99HighPart77_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart77 ⟨⟨35/64,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart75 : Tree := .split .a range90to99HighPart76 range90to99HighPart77
private theorem range90to99HighPart75_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart75 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart76_ok,range90to99HighPart77_ok⟩

private def range90to99HighPart78 : Tree := centroidTree%
  "120879 119625 a 113847 r 120515 119217 a 113775 r s 118853 118417 s a"
private theorem range90to99HighPart78_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart78 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart74 : Tree := .split .a range90to99HighPart75 range90to99HighPart78
private theorem range90to99HighPart74_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart74 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart75_ok,range90to99HighPart78_ok⟩

private def range90to99HighPart80 : Tree := centroidTree%
  "0 134342877 r 0 134342779 r s 134341695 134341577 s a 113681 r 134340463 134339189 a 113681 r a 120151 0 a 113681 r 0 113681 r a a"
private theorem range90to99HighPart80_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart80 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart82 : Tree := centroidTree%
  "0 134342681 r 0 134342405 134341779 a r s 134341459 134341339 s a 134340185 134338869 a a 0 0 a a"
private theorem range90to99HighPart82_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart82 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart84 : Tree := centroidTree%
  "113609"
private theorem range90to99HighPart84_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart84 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart86 : Tree := centroidTree%
  "113571 0 r 113571 0 r a 113571 0 r 134331299 0 r a a"
private theorem range90to99HighPart86_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart86 ⟨⟨7/16,21/32⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart87 : Tree := centroidTree%
  "134331299 86773 0 63559 0 s 63559 63525 0 s 63525 0 s a s a 63559 63525 63493 0 r s 63525 63493 0 r s a s 63559 63525 63493"
  "0 r s 63525 63493 0 r s a s a a a r r"
private theorem range90to99HighPart87_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart87 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart85 : Tree := .split .a range90to99HighPart86 range90to99HighPart87
private theorem range90to99HighPart85_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart85 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart86_ok,range90to99HighPart87_ok⟩

private def range90to99HighPart83 : Tree := .split .s range90to99HighPart84 range90to99HighPart85
private theorem range90to99HighPart83_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart83 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart84_ok,range90to99HighPart85_ok⟩

private def range90to99HighPart81 : Tree := .split .r range90to99HighPart82 range90to99HighPart83
private theorem range90to99HighPart81_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart81 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart82_ok,range90to99HighPart83_ok⟩

private def range90to99HighPart79 : Tree := .split .s range90to99HighPart80 range90to99HighPart81
private theorem range90to99HighPart79_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart79 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart80_ok,range90to99HighPart81_ok⟩

private def range90to99HighPart73 : Tree := .split .s range90to99HighPart74 range90to99HighPart79
private theorem range90to99HighPart73_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart73 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart74_ok,range90to99HighPart79_ok⟩

private def range90to99HighPart61 : Tree := .split .s range90to99HighPart62 range90to99HighPart73
private theorem range90to99HighPart61_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart61 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart62_ok,range90to99HighPart73_ok⟩

private def range90to99HighPart5 : Tree := .split .a range90to99HighPart6 range90to99HighPart61
private theorem range90to99HighPart5_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart6_ok,range90to99HighPart61_ok⟩

private def range90to99HighPart3 : Tree := .split .s range90to99HighPart4 range90to99HighPart5
private theorem range90to99HighPart3_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart4_ok,range90to99HighPart5_ok⟩

private def range90to99HighPart89 : Tree := centroidTree%
  "67219349 67223245 116245 118057 117363 a s 67225109 116247 115121 a s a 114325 r 67224117 67221949 a a s 67221583 67219557 a 110883 108653 a s 67218597 67216463 s a a"
  "s"
private theorem range90to99HighPart89_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart89 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart91 : Tree := centroidTree%
  "117915 116765 a 114179 r 117367 116169 a 114087 r s 117343 s 67224997 114889 s a 113813 111449 a 112375 109813 a s a 67219097 108497 s 105465 a a"
private theorem range90to99HighPart91_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart91 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart93 : Tree := centroidTree%
  "0 0 a 0 s 0 a 0 a"
private theorem range90to99HighPart93_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart93 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart95 : Tree := centroidTree%
  "134331575"
private theorem range90to99HighPart95_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart95 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart98 : Tree := centroidTree%
  "134331409"
private theorem range90to99HighPart98_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart98 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart100 : Tree := centroidTree%
  "134331337"
private theorem range90to99HighPart100_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart100 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart102 : Tree := centroidTree%
  "134331299"
private theorem range90to99HighPart102_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart102 ⟨⟨7/8,21/16⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart104 : Tree := centroidTree%
  "86773"
private theorem range90to99HighPart104_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart104 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart107 : Tree := centroidTree%
  "86749"
private theorem range90to99HighPart107_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart107 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart109 : Tree := centroidTree%
  "63525 63493 4 r s 63525 63493 4 r s a 63525 63493 4 r s 63525 63493 4 r s a a 63525 63493 4 r s 63525 63493 4 r"
  "s a 63525 63493 4 r s 63525 63493 4 r s a a a"
private theorem range90to99HighPart109_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart109 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart110 : Tree := centroidTree%
  "63525 63493 4 r s 63525 63493 4 r s a 63525 0 4 r s 63525 0 4 r s a a 63525 0 4 r s 63525 0 4 r"
  "s a 63525 0 4 r s 63525 0 s a a a"
private theorem range90to99HighPart110_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart110 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart108 : Tree := .split .a range90to99HighPart109 range90to99HighPart110
private theorem range90to99HighPart108_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart108 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart109_ok,range90to99HighPart110_ok⟩

private def range90to99HighPart106 : Tree := .split .r range90to99HighPart107 range90to99HighPart108
private theorem range90to99HighPart106_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart106 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart107_ok,range90to99HighPart108_ok⟩

private def range90to99HighPart111 : Tree := centroidTree%
  "0 63525 0 s 0 a r 0 a 0 a 0 a"
private theorem range90to99HighPart111_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart111 ⟨⟨35/32,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart105 : Tree := .split .a range90to99HighPart106 range90to99HighPart111
private theorem range90to99HighPart105_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart105 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart106_ok,range90to99HighPart111_ok⟩

private def range90to99HighPart103 : Tree := .split .s range90to99HighPart104 range90to99HighPart105
private theorem range90to99HighPart103_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart103 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart104_ok,range90to99HighPart105_ok⟩

private def range90to99HighPart101 : Tree := .split .r range90to99HighPart102 range90to99HighPart103
private theorem range90to99HighPart101_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart101 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart102_ok,range90to99HighPart103_ok⟩

private def range90to99HighPart99 : Tree := .split .s range90to99HighPart100 range90to99HighPart101
private theorem range90to99HighPart99_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart99 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart100_ok,range90to99HighPart101_ok⟩

private def range90to99HighPart97 : Tree := .split .s range90to99HighPart98 range90to99HighPart99
private theorem range90to99HighPart97_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart97 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart98_ok,range90to99HighPart99_ok⟩

private def range90to99HighPart112 : Tree := centroidTree%
  "103541 0 s 0 a 0 a"
private theorem range90to99HighPart112_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart112 ⟨⟨21/16,7/4⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart96 : Tree := .split .a range90to99HighPart97 range90to99HighPart112
private theorem range90to99HighPart96_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart96 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart97_ok,range90to99HighPart112_ok⟩

private def range90to99HighPart94 : Tree := .split .s range90to99HighPart95 range90to99HighPart96
private theorem range90to99HighPart94_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart94 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart95_ok,range90to99HighPart96_ok⟩

private def range90to99HighPart92 : Tree := .split .r range90to99HighPart93 range90to99HighPart94
private theorem range90to99HighPart92_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart92 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart93_ok,range90to99HighPart94_ok⟩

private def range90to99HighPart90 : Tree := .split .s range90to99HighPart91 range90to99HighPart92
private theorem range90to99HighPart90_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart90 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart91_ok,range90to99HighPart92_ok⟩

private def range90to99HighPart88 : Tree := .split .s range90to99HighPart89 range90to99HighPart90
private theorem range90to99HighPart88_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart88 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart89_ok,range90to99HighPart90_ok⟩

private def range90to99HighPart2 : Tree := .split .a range90to99HighPart3 range90to99HighPart88
private theorem range90to99HighPart2_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart3_ok,range90to99HighPart88_ok⟩

private def range90to99HighPart0 : Tree := .split .s range90to99HighPart1 range90to99HighPart2
private theorem range90to99HighPart0_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart1_ok,range90to99HighPart2_ok⟩

private def range90to99HighPart114 : Tree := centroidTree%
  "67210737 79177 67200619 67205909 67210397 67207397 a 67204381 67201353 a a s s s a"
private theorem range90to99HighPart114_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart114 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart116 : Tree := centroidTree%
  "67215195 67217075 s 67215195 67213357 s a 67214535 67210403 a s 67212963 67209591 s 67209583 a 97355 93131 a s a 67206177 67202749 a 67200327 s 67199301 67195841 a 67191921 s a"
  "a"
private theorem range90to99HighPart116_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart116 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart117 : Tree := centroidTree%
  "100589 95631 a 0 0 a s 93445 0 s a 0 0 a a"
private theorem range90to99HighPart117_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart117 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99HighPart115 : Tree := .split .s range90to99HighPart116 range90to99HighPart117
private theorem range90to99HighPart115_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart115 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart116_ok,range90to99HighPart117_ok⟩

private def range90to99HighPart113 : Tree := .split .s range90to99HighPart114 range90to99HighPart115
private theorem range90to99HighPart113_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighPart113 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart114_ok,range90to99HighPart115_ok⟩

def range90to99HighTree : Tree := .split .a range90to99HighPart0 range90to99HighPart113
private theorem range90to99HighTree_ok : accepts sharedFloor WideLog.register (1) range90to99High range90to99HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99HighPart0_ok,range90to99HighPart113_ok⟩

theorem range90to99High_checked : check sharedFloor WideLog.register (1) range90to99High range90to99HighTree range90to99Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,range90to99HighTree_ok⟩

def range90to99Low : Band := ⟨89,98,22272/10000,44996/10000⟩

private def range90to99LowPart1 : Tree := centroidTree%
  "101873"
private theorem range90to99LowPart1_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart4 : Tree := centroidTree%
  "118057"
private theorem range90to99LowPart4_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart7 : Tree := centroidTree%
  "124863"
private theorem range90to99LowPart7_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart9 : Tree := centroidTree%
  "2"
private theorem range90to99LowPart9_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart13 : Tree := centroidTree%
  "2"
private theorem range90to99LowPart13_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart13 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart16 : Tree := centroidTree%
  "2"
private theorem range90to99LowPart16_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart16 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart18 : Tree := centroidTree%
  "6"
private theorem range90to99LowPart18_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart18 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart20 : Tree := centroidTree%
  "2 1 2 6 1 6 134345031 s r 134345023 s a a 2 1 2 134345249 a r s 1 134345137 134345007 a r 1 134345121 134344991 a r s a"
  "s r a"
private theorem range90to99LowPart20_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart20 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart21 : Tree := centroidTree%
  "2 2 6 6 134345031 s 6 134345031 s r 134345023 s a a 134345375 r 2 2 134345249 a 2 134345249 a r 127145 r s 134345137 134345007 a 134345137 134345007"
  "a r 134345121 134344991 a 134345121 134344991 a r s 134345167 r a s a"
private theorem range90to99LowPart21_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart21 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart19 : Tree := .split .r range90to99LowPart20 range90to99LowPart21
private theorem range90to99LowPart19_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart19 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart20_ok,range90to99LowPart21_ok⟩

private def range90to99LowPart17 : Tree := .split .s range90to99LowPart18 range90to99LowPart19
private theorem range90to99LowPart17_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart17 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart18_ok,range90to99LowPart19_ok⟩

private def range90to99LowPart15 : Tree := .split .a range90to99LowPart16 range90to99LowPart17
private theorem range90to99LowPart15_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart15 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart16_ok,range90to99LowPart17_ok⟩

private def range90to99LowPart22 : Tree := centroidTree%
  "121925"
private theorem range90to99LowPart22_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart22 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart14 : Tree := .split .r range90to99LowPart15 range90to99LowPart22
private theorem range90to99LowPart14_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart14 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart15_ok,range90to99LowPart22_ok⟩

private def range90to99LowPart12 : Tree := .split .s range90to99LowPart13 range90to99LowPart14
private theorem range90to99LowPart12_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart13_ok,range90to99LowPart14_ok⟩

private def range90to99LowPart27 : Tree := centroidTree%
  "125669"
private theorem range90to99LowPart27_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart27 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart29 : Tree := centroidTree%
  "126467"
private theorem range90to99LowPart29_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart29 ⟨⟨21/64,91/256⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart31 : Tree := centroidTree%
  "126069 1 126269 1 134344195 134344195 a r s 1 134343997 134343997 a r 1 134344195 134344069 a r s a r s"
private theorem range90to99LowPart31_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart31 ⟨⟨91/256,49/128⟩,⟨0,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart32 : Tree := centroidTree%
  "126069 126269 134344195 134344195 a 134344195 134344195 a r 134344195 134344195 a 134344029 r r s 134343997 134343997 a 134343997 134343997 a r 134344195 134344069 a 134344195 134344069 a r s 134343997"
  "134343997 a 134343997 r 134344195 134344069 a 134344029 r s r a s"
private theorem range90to99LowPart32_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart32 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart30 : Tree := .split .r range90to99LowPart31 range90to99LowPart32
private theorem range90to99LowPart30_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart30 ⟨⟨91/256,49/128⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart31_ok,range90to99LowPart32_ok⟩

private def range90to99LowPart28 : Tree := .split .a range90to99LowPart29 range90to99LowPart30
private theorem range90to99LowPart28_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart28 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart29_ok,range90to99LowPart30_ok⟩

private def range90to99LowPart26 : Tree := .split .s range90to99LowPart27 range90to99LowPart28
private theorem range90to99LowPart26_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart26 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart27_ok,range90to99LowPart28_ok⟩

private def range90to99LowPart34 : Tree := centroidTree%
  "1 125669 125267 125469 134343397 s s a 125267 134342995 a 134343397 1 a s a 125869 1 134343797 134343797 a r s 134343991 s 134343763 134343719 s a 134343489 1 a"
  "1 s a s r"
private theorem range90to99LowPart34_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart34 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart36 : Tree := centroidTree%
  "125669 125267 125469 134343397 s 125469 134343397 s r s a 125267 134342995 a 125267 134342995 a r 134343397 134343261 a 134343397 134343261 a r s a"
private theorem range90to99LowPart36_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart36 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart37 : Tree := centroidTree%
  "125869 134343797 134343797 a 134343797 134343797 a r s 125869 134343797 134343797 a 134343797 r s r 134343991 s 134343763 134343719 s a 134343489 134343213 a 134343489 134343213 a r 134343443 134343163"
  "a 134343443 134343163 a r s a"
private theorem range90to99LowPart37_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart37 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart35 : Tree := .split .s range90to99LowPart36 range90to99LowPart37
private theorem range90to99LowPart35_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart35 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart36_ok,range90to99LowPart37_ok⟩

private def range90to99LowPart33 : Tree := .split .r range90to99LowPart34 range90to99LowPart35
private theorem range90to99LowPart33_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart33 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart34_ok,range90to99LowPart35_ok⟩

private def range90to99LowPart25 : Tree := .split .a range90to99LowPart26 range90to99LowPart33
private theorem range90to99LowPart25_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart25 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart26_ok,range90to99LowPart33_ok⟩

private def range90to99LowPart38 : Tree := centroidTree%
  "124595"
private theorem range90to99LowPart38_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart38 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart24 : Tree := .split .r range90to99LowPart25 range90to99LowPart38
private theorem range90to99LowPart24_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart24 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart25_ok,range90to99LowPart38_ok⟩

private def range90to99LowPart43 : Tree := centroidTree%
  "1"
private theorem range90to99LowPart43_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart43 ⟨⟨21/64,49/128⟩,⟨0,1/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart46 : Tree := centroidTree%
  "2 6 1 6 134344591 s r s a 1 126567 134344393 s r 134344591 s 134344585 a a 1 6 134344787 a r 1 134344925 134344795 a r s 1 134344681"
  "134344549 a r 1 134344663 134344531 a r s a s"
private theorem range90to99LowPart46_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart46 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart47 : Tree := centroidTree%
  "1 134344393 134344319 a r 1 134344433 134344299 a r s 1 134344415 134344281 a r 134344431 s s 134344221 134344201 s 134344181 s a"
private theorem range90to99LowPart47_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart47 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart45 : Tree := .split .a range90to99LowPart46 range90to99LowPart47
private theorem range90to99LowPart45_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart45 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart46_ok,range90to99LowPart47_ok⟩

private def range90to99LowPart48 : Tree := centroidTree%
  "1 134344909 134344777 a r 1 134344893 134344761 a r s 1 134344875 134344743 a r 1 134344859 134344727 a r s s 1 134344645 134344513 a r 134344661 s 134344643 s"
  "a 134344413 134344141 a 134344375 134344101 a s a"
private theorem range90to99LowPart48_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart48 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart44 : Tree := .split .s range90to99LowPart45 range90to99LowPart48
private theorem range90to99LowPart44_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart44 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart45_ok,range90to99LowPart48_ok⟩

private def range90to99LowPart42 : Tree := .split .r range90to99LowPart43 range90to99LowPart44
private theorem range90to99LowPart42_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart42 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart43_ok,range90to99LowPart44_ok⟩

private def range90to99LowPart53 : Tree := centroidTree%
  "2 6 6 134344591 s 6 134344591 s r s a 126567 134344393 s 126567 134344393 s r 134344591 s 134344585 a a"
private theorem range90to99LowPart53_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart53 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart54 : Tree := centroidTree%
  "6 134344787 a 6 134344787 a r 134344925 134344795 a 134344925 134344795 a r s 134344681 134344549 a 134344681 134344549 a r 134344663 134344531 a 134344663 134344531 a r s a"
private theorem range90to99LowPart54_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart54 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart52 : Tree := .split .s range90to99LowPart53 range90to99LowPart54
private theorem range90to99LowPart52_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart52 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart53_ok,range90to99LowPart54_ok⟩

private def range90to99LowPart55 : Tree := centroidTree%
  "134344393 134344319 a 134344393 134344319 a r 134344433 134344299 a 134344433 134344299 a r s 134344415 134344281 a 134344415 134344281 a r 134344431 s s 134344221 134344201 s 134344181 s a"
private theorem range90to99LowPart55_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart55 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart51 : Tree := .split .a range90to99LowPart52 range90to99LowPart55
private theorem range90to99LowPart51_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart51 ⟨⟨21/64,49/128⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart52_ok,range90to99LowPart55_ok⟩

private def range90to99LowPart57 : Tree := centroidTree%
  "134344909 134344777 a 134344909 134344777 a r 134344893 134344761 a 134344893 134344761 a r s 134344875 134344743 a 134344875 134344743 a r 134344859 134344727 a 134344859 134344727 a r s s 134344645"
  "134344513 a 134344645 134344513 a r 134344661 s 134344643 s a"
private theorem range90to99LowPart57_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart57 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart58 : Tree := centroidTree%
  "134344413 134344141 a 134344375 134344101 a s"
private theorem range90to99LowPart58_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart58 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart56 : Tree := .split .a range90to99LowPart57 range90to99LowPart58
private theorem range90to99LowPart56_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart56 ⟨⟨21/64,49/128⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart57_ok,range90to99LowPart58_ok⟩

private def range90to99LowPart50 : Tree := .split .s range90to99LowPart51 range90to99LowPart56
private theorem range90to99LowPart50_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart50 ⟨⟨21/64,49/128⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart51_ok,range90to99LowPart56_ok⟩

private def range90to99LowPart61 : Tree := centroidTree%
  "2 6 6 134344591 s s a 126567 134344393 s 134344591 s 134344585 a a 6 134344787 a 134344957 s 134344681 134344549 a 134344697 s a s 134344393 134344319 a 134344433 134344299"
  "a s 134344415 134344281 a 134344431 s s 134344221 134344201 s 134344181 s a a"
private theorem range90to99LowPart61_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart61 ⟨⟨21/64,49/128⟩,⟨3/8,7/16⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart62 : Tree := centroidTree%
  "125985"
private theorem range90to99LowPart62_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart62 ⟨⟨21/64,49/128⟩,⟨7/16,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart60 : Tree := .split .r range90to99LowPart61 range90to99LowPart62
private theorem range90to99LowPart60_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart60 ⟨⟨21/64,49/128⟩,⟨3/8,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart61_ok,range90to99LowPart62_ok⟩

private def range90to99LowPart63 : Tree := centroidTree%
  "134345003 134344481 a"
private theorem range90to99LowPart63_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart63 ⟨⟨21/64,49/128⟩,⟨3/8,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart59 : Tree := .split .s range90to99LowPart60 range90to99LowPart63
private theorem range90to99LowPart59_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart59 ⟨⟨21/64,49/128⟩,⟨3/8,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart60_ok,range90to99LowPart63_ok⟩

private def range90to99LowPart49 : Tree := .split .r range90to99LowPart50 range90to99LowPart59
private theorem range90to99LowPart49_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart49 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart50_ok,range90to99LowPart59_ok⟩

private def range90to99LowPart41 : Tree := .split .r range90to99LowPart42 range90to99LowPart49
private theorem range90to99LowPart41_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart41 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart42_ok,range90to99LowPart49_ok⟩

private def range90to99LowPart65 : Tree := centroidTree%
  "1 134343949 1 a r 1 134343907 1 a r s 134343949 134343675 a 134343949 134343675 a r 134343907 134343631 a 134343907 134343631 a r s r 1 134343865 134343587 a 134343941"
  "r 134343825 134343543 a 134343899 r s r s"
private theorem range90to99LowPart65_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart65 ⟨⟨49/128,105/256⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart66 : Tree := centroidTree%
  "1 134343397 134343115 a 134343397 134343115 a r 134343429 s r 134343383 s"
private theorem range90to99LowPart66_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart66 ⟨⟨105/256,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart64 : Tree := .split .a range90to99LowPart65 range90to99LowPart66
private theorem range90to99LowPart64_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart64 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart65_ok,range90to99LowPart66_ok⟩

private def range90to99LowPart40 : Tree := .split .a range90to99LowPart41 range90to99LowPart64
private theorem range90to99LowPart40_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart40 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart41_ok,range90to99LowPart64_ok⟩

private def range90to99LowPart67 : Tree := centroidTree%
  "121925"
private theorem range90to99LowPart67_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart67 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart39 : Tree := .split .r range90to99LowPart40 range90to99LowPart67
private theorem range90to99LowPart39_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart39 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart40_ok,range90to99LowPart67_ok⟩

private def range90to99LowPart23 : Tree := .split .s range90to99LowPart24 range90to99LowPart39
private theorem range90to99LowPart23_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart23 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart24_ok,range90to99LowPart39_ok⟩

private def range90to99LowPart11 : Tree := .split .a range90to99LowPart12 range90to99LowPart23
private theorem range90to99LowPart11_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart12_ok,range90to99LowPart23_ok⟩

private def range90to99LowPart72 : Tree := centroidTree%
  "2 2 2 2 1 2 1 2 136573801 a r s r 2 2 136573801 a 127459 r s 124865 r r a s a s"
private theorem range90to99LowPart72_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart72 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart76 : Tree := centroidTree%
  "2 1 2 1 2 134345461 a r 1 134345575 134345447 a r s a r s"
private theorem range90to99LowPart76_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart76 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart77 : Tree := centroidTree%
  "1 1 134345363 134345235 a r 1 134345349 134345219 a r s 1 134345335 134345205 a r 1 134345319 134345191 a r s s 1 134345105 134344975 a r 1 134345089 134344959"
  "a r s 134345105 134345091 s s a r"
private theorem range90to99LowPart77_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart77 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart75 : Tree := .split .a range90to99LowPart76 range90to99LowPart77
private theorem range90to99LowPart75_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart75 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart76_ok,range90to99LowPart77_ok⟩

private def range90to99LowPart79 : Tree := centroidTree%
  "1"
private theorem range90to99LowPart79_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart79 ⟨⟨35/128,21/64⟩,⟨0,1/8⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart80 : Tree := centroidTree%
  "6 1 2 134345675 a r s 1 134345787 134345661 a r 1 134345775 134345649 a r s s 1 134345561 134345435 a r 1 134345549 134345421 a r s 1 134345535"
  "134345407 a r 134345549 s s a 134345335 134345321 s 134345307 s 134345075 a a"
private theorem range90to99LowPart80_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart80 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart78 : Tree := .split .r range90to99LowPart79 range90to99LowPart80
private theorem range90to99LowPart78_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart78 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart79_ok,range90to99LowPart80_ok⟩

private def range90to99LowPart74 : Tree := .split .s range90to99LowPart75 range90to99LowPart78
private theorem range90to99LowPart74_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart74 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart75_ok,range90to99LowPart78_ok⟩

private def range90to99LowPart83 : Tree := centroidTree%
  "2 2 2 134345461 a 2 134345461 a r 134345575 134345447 a 134345575 134345447 a r s a 126169 r s"
private theorem range90to99LowPart83_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart83 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart84 : Tree := centroidTree%
  "134345363 134345349 s 126831 r 134345335 s 134345235 a 134345105 134344975 a 134345105 134344975 a r 134345089 134344959 a 134345089 134344959 a r s 126831 r 134345105 134345091 s 126169 r s"
  "a"
private theorem range90to99LowPart84_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart84 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart82 : Tree := .split .a range90to99LowPart83 range90to99LowPart84
private theorem range90to99LowPart82_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart82 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart83_ok,range90to99LowPart84_ok⟩

private def range90to99LowPart86 : Tree := centroidTree%
  "6 2 134345675 a 134345825 r s 134345787 134345661 a 134345515 r 134345775 134345649 a 127459 r s s 134345561 134345435 a 134345589 r 134345549 134345421 a 134345575 r s 134345535 134345407"
  "a 134345515 r 134345549 s s a 125519 r"
private theorem range90to99LowPart86_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart86 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart87 : Tree := centroidTree%
  "134345305 134345175 a 134345335 r 134345321 s 125519 r 134345307 s 134345075 a"
private theorem range90to99LowPart87_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart87 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart85 : Tree := .split .a range90to99LowPart86 range90to99LowPart87
private theorem range90to99LowPart85_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart85 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart86_ok,range90to99LowPart87_ok⟩

private def range90to99LowPart81 : Tree := .split .s range90to99LowPart82 range90to99LowPart85
private theorem range90to99LowPart81_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart81 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart82_ok,range90to99LowPart85_ok⟩

private def range90to99LowPart73 : Tree := .split .r range90to99LowPart74 range90to99LowPart81
private theorem range90to99LowPart73_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart73 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart74_ok,range90to99LowPart81_ok⟩

private def range90to99LowPart71 : Tree := .split .a range90to99LowPart72 range90to99LowPart73
private theorem range90to99LowPart71_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart71 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart72_ok,range90to99LowPart73_ok⟩

private def range90to99LowPart88 : Tree := centroidTree%
  "119193"
private theorem range90to99LowPart88_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart88 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart70 : Tree := .split .r range90to99LowPart71 range90to99LowPart88
private theorem range90to99LowPart70_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart70 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart71_ok,range90to99LowPart88_ok⟩

private def range90to99LowPart93 : Tree := centroidTree%
  "2 2 1045401 a 2 1045401 a r 783419 0 a 783419 1045429 a r s s"
private theorem range90to99LowPart93_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart93 ⟨⟨7/32,63/256⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart94 : Tree := centroidTree%
  "1569711 1 1 2 136573821 a r 1 1962779 136573839 a r s r 1 1 1962797 136573857 a r 136574121 s r s a 1569743 1 a 1569743 136574157 a r"
  "0 1569775 134345967 a r s s"
private theorem range90to99LowPart94_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart94 ⟨⟨63/256,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart92 : Tree := .split .a range90to99LowPart93 range90to99LowPart94
private theorem range90to99LowPart92_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart92 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart93_ok,range90to99LowPart94_ok⟩

private def range90to99LowPart95 : Tree := centroidTree%
  "1 1 134345763 134345635 a r 134345777 s r 134345765 s 134345739 s 134345537 134345483 s a 1 134345277 134345013 a r 1 134345249 134344983 a r s 134345281 1 s s"
  "a"
private theorem range90to99LowPart95_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart95 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart91 : Tree := .split .a range90to99LowPart92 range90to99LowPart95
private theorem range90to99LowPart91_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart91 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart92_ok,range90to99LowPart95_ok⟩

private def range90to99LowPart98 : Tree := centroidTree%
  "2 1569711 2 136573821 a 127145 r 1962779 136573839 a 126815 r s 1962797 136573857 a 126483 r 136574121 s s a a 134345941 s"
private theorem range90to99LowPart98_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart98 ⟨⟨7/32,35/128⟩,⟨1/4,3/8⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart99 : Tree := centroidTree%
  "134345763 134345635 a 127145 r 134345777 s 134345765 s 134345537 a 134345277 134345013 a 134345249 134344983 a s a 134345793 134345281 a s"
private theorem range90to99LowPart99_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart99 ⟨⟨35/128,21/64⟩,⟨1/4,3/8⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart97 : Tree := .split .a range90to99LowPart98 range90to99LowPart99
private theorem range90to99LowPart97_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart97 ⟨⟨7/32,21/64⟩,⟨1/4,3/8⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart98_ok,range90to99LowPart99_ok⟩

private def range90to99LowPart100 : Tree := centroidTree%
  "124209"
private theorem range90to99LowPart100_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart100 ⟨⟨7/32,21/64⟩,⟨3/8,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart96 : Tree := .split .r range90to99LowPart97 range90to99LowPart100
private theorem range90to99LowPart96_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart96 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart97_ok,range90to99LowPart100_ok⟩

private def range90to99LowPart90 : Tree := .split .r range90to99LowPart91 range90to99LowPart96
private theorem range90to99LowPart90_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart90 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart91_ok,range90to99LowPart96_ok⟩

private def range90to99LowPart101 : Tree := centroidTree%
  "116399"
private theorem range90to99LowPart101_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart101 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart89 : Tree := .split .r range90to99LowPart90 range90to99LowPart101
private theorem range90to99LowPart89_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart89 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart90_ok,range90to99LowPart101_ok⟩

private def range90to99LowPart69 : Tree := .split .s range90to99LowPart70 range90to99LowPart89
private theorem range90to99LowPart69_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart69 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart70_ok,range90to99LowPart89_ok⟩

private def range90to99LowPart105 : Tree := centroidTree%
  "134344875 134344843 s 134344809 s 134344609 a 1 134344337 1 a r 1 1 1 a r s 1 s a 1 a"
private theorem range90to99LowPart105_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart105 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart106 : Tree := centroidTree%
  "134344875 134344843 s 134344809 s 134344609 a 134344337 134344063 a 134344407 r 134344301 134344023 a 134343897 r s 134344333 s a 134343857 134343291 a 134343775 134343199 a s a"
private theorem range90to99LowPart106_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart106 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart104 : Tree := .split .r range90to99LowPart105 range90to99LowPart106
private theorem range90to99LowPart104_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart104 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart105_ok,range90to99LowPart106_ok⟩

private def range90to99LowPart107 : Tree := centroidTree%
  "119193"
private theorem range90to99LowPart107_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart107 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart103 : Tree := .split .r range90to99LowPart104 range90to99LowPart107
private theorem range90to99LowPart103_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart103 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart104_ok,range90to99LowPart107_ok⟩

private def range90to99LowPart108 : Tree := centroidTree%
  "1 134344809 134344777 s r 134344745 s 116399 r 134344261 a 1 134343693 134343107 a r 1 134343611 134343015 a r s 116399 r a"
private theorem range90to99LowPart108_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart108 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart102 : Tree := .split .s range90to99LowPart103 range90to99LowPart108
private theorem range90to99LowPart102_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart102 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart103_ok,range90to99LowPart108_ok⟩

private def range90to99LowPart68 : Tree := .split .a range90to99LowPart69 range90to99LowPart102
private theorem range90to99LowPart68_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart68 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart69_ok,range90to99LowPart102_ok⟩

private def range90to99LowPart10 : Tree := .split .s range90to99LowPart11 range90to99LowPart68
private theorem range90to99LowPart10_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart11_ok,range90to99LowPart68_ok⟩

private def range90to99LowPart8 : Tree := .split .a range90to99LowPart9 range90to99LowPart10
private theorem range90to99LowPart8_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart9_ok,range90to99LowPart10_ok⟩

private def range90to99LowPart6 : Tree := .split .s range90to99LowPart7 range90to99LowPart8
private theorem range90to99LowPart6_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart7_ok,range90to99LowPart8_ok⟩

private def range90to99LowPart113 : Tree := centroidTree%
  "121543"
private theorem range90to99LowPart113_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart113 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart116 : Tree := centroidTree%
  "123223"
private theorem range90to99LowPart116_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart116 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart118 : Tree := centroidTree%
  "124049 124457 1 124863 1 a r s 124457 124863 134342591 a 124863 134342591 a r s r 1 124457 134342185 a 124457 134342185 a r 134342529 134342247 a 134342529 134342247 a"
  "r s r a s"
private theorem range90to99LowPart118_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart118 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart119 : Tree := centroidTree%
  "1 123637 124049 134341777 a 124049 134341777 a r s r 1 134342023 124009 a 134342023 124009 a r 134342053 s r s 1 134341365 134341609 s r 134341543 s a"
private theorem range90to99LowPart119_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart119 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart117 : Tree := .split .a range90to99LowPart118 range90to99LowPart119
private theorem range90to99LowPart117_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart117 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart118_ok,range90to99LowPart119_ok⟩

private def range90to99LowPart115 : Tree := .split .s range90to99LowPart116 range90to99LowPart117
private theorem range90to99LowPart115_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart115 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart116_ok,range90to99LowPart117_ok⟩

private def range90to99LowPart120 : Tree := centroidTree%
  "123223 134341107 134340965 s s 122389 134340681 s 122801 s a 122389 122377 s 122213 s 121969 a a"
private theorem range90to99LowPart120_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart120 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart114 : Tree := .split .a range90to99LowPart115 range90to99LowPart120
private theorem range90to99LowPart114_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart114 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart115_ok,range90to99LowPart120_ok⟩

private def range90to99LowPart112 : Tree := .split .s range90to99LowPart113 range90to99LowPart114
private theorem range90to99LowPart112_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart112 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart113_ok,range90to99LowPart114_ok⟩

private def range90to99LowPart122 : Tree := centroidTree%
  "119823 1 1 a s 119823 120689 121543 120999 a s 120627 120051 a 120417 119831 a s a s r 118945 1 119703 119127 a r s 119711 s 118945 118799"
  "s 118547 s a a"
private theorem range90to99LowPart122_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart122 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart123 : Tree := centroidTree%
  "1 121389 120801 a r 1 121203 120605 a r s 121243 s 120443 a 119255 118047 a 118801 117545 a s a"
private theorem range90to99LowPart123_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart123 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart121 : Tree := .split .s range90to99LowPart122 range90to99LowPart123
private theorem range90to99LowPart121_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart121 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart122_ok,range90to99LowPart123_ok⟩

private def range90to99LowPart111 : Tree := .split .a range90to99LowPart112 range90to99LowPart121
private theorem range90to99LowPart111_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart111 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart112_ok,range90to99LowPart121_ok⟩

private def range90to99LowPart129 : Tree := centroidTree%
  "1 134342995 134342755 a 134342995 134342755 a r 134342983 134342701 a 134342983 134342701 a r s r 1 134342931 134342647 a 134342931 134342647 a r 134342963 s r s 134342913 134342811 s"
  "s"
private theorem range90to99LowPart129_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart129 ⟨⟨7/16,119/256⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart130 : Tree := centroidTree%
  "1 134342473 134342187 a 134342473 134342187 a r 134342505 s r 134342449 s 134342337 s"
private theorem range90to99LowPart130_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart130 ⟨⟨119/256,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart128 : Tree := .split .a range90to99LowPart129 range90to99LowPart130
private theorem range90to99LowPart128_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart128 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart129_ok,range90to99LowPart130_ok⟩

private def range90to99LowPart131 : Tree := centroidTree%
  "134341991 134341869 s 134341749 s 134341411 123419 s a"
private theorem range90to99LowPart131_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart131 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart127 : Tree := .split .a range90to99LowPart128 range90to99LowPart131
private theorem range90to99LowPart127_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart127 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart128_ok,range90to99LowPart131_ok⟩

private def range90to99LowPart132 : Tree := centroidTree%
  "1 123093 122493 a r 1 122951 122341 a r s 134340741 134340603 s s 134339831 121943 s 121781 s a"
private theorem range90to99LowPart132_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart132 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart126 : Tree := .split .a range90to99LowPart127 range90to99LowPart132
private theorem range90to99LowPart126_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart126 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart127_ok,range90to99LowPart132_ok⟩

private def range90to99LowPart133 : Tree := centroidTree%
  "1 134342709 124385 a r 1 134342609 124275 a r s 134342681 s 134341695 134341459 s a 122735 121461 a 122457 121141 a s a"
private theorem range90to99LowPart133_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart133 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart125 : Tree := .split .s range90to99LowPart126 range90to99LowPart133
private theorem range90to99LowPart125_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart125 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart126_ok,range90to99LowPart133_ok⟩

private def range90to99LowPart134 : Tree := centroidTree%
  "120879 119625 a 120515 119217 a s 120151 118807 a 119787 118399 a s s 118853 117979 s a"
private theorem range90to99LowPart134_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart134 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart124 : Tree := .split .a range90to99LowPart125 range90to99LowPart134
private theorem range90to99LowPart124_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart124 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart125_ok,range90to99LowPart134_ok⟩

private def range90to99LowPart110 : Tree := .split .s range90to99LowPart111 range90to99LowPart124
private theorem range90to99LowPart110_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart110 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart111_ok,range90to99LowPart124_ok⟩

private def range90to99LowPart137 : Tree := centroidTree%
  "121543 123223 134342591 s 122389 123223 134340681 a s 122389 121969 a 134340311 s a 134340951 r 120105 r 107109 r 134341653 s a s"
private theorem range90to99LowPart137_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart137 ⟨⟨7/16,21/32⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart138 : Tree := centroidTree%
  "119823 120689 121543 120999 a s 120627 120051 a 120417 119831 a s a s 118945 119703 119127 a s 119711 s 118945 118799 s 118547 s a a 121389 120801 a"
  "134339153 s 121243 s 120443 a 119255 118047 a 134337017 s a s 113089 r"
private theorem range90to99LowPart138_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart138 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart136 : Tree := .split .a range90to99LowPart137 range90to99LowPart138
private theorem range90to99LowPart136_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart136 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart137_ok,range90to99LowPart138_ok⟩

private def range90to99LowPart139 : Tree := centroidTree%
  "134342323 134339823 a"
private theorem range90to99LowPart139_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart139 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart135 : Tree := .split .s range90to99LowPart136 range90to99LowPart139
private theorem range90to99LowPart135_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart135 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart136_ok,range90to99LowPart139_ok⟩

private def range90to99LowPart109 : Tree := .split .r range90to99LowPart110 range90to99LowPart135
private theorem range90to99LowPart109_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart109 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart110_ok,range90to99LowPart135_ok⟩

private def range90to99LowPart5 : Tree := .split .a range90to99LowPart6 range90to99LowPart109
private theorem range90to99LowPart5_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart6_ok,range90to99LowPart109_ok⟩

private def range90to99LowPart3 : Tree := .split .s range90to99LowPart4 range90to99LowPart5
private theorem range90to99LowPart3_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart4_ok,range90to99LowPart5_ok⟩

private def range90to99LowPart141 : Tree := centroidTree%
  "110485 114381 116245 118057 117363 a 118057 117363 a r s 67225109 116247 115121 a 116247 115121 a r s a s 67223245 67224117 67221949 a s a s 67219349 67221583 67219557"
  "a 110883 108653 a s 67218597 67216463 s a s a"
private theorem range90to99LowPart141_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart141 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart143 : Tree := centroidTree%
  "117915 116765 a 117915 116765 a r 117367 116169 a 117367 116169 a r s 117343 s 67224997 114889 s a 113813 111449 a 112375 109813 a s a 67219097 108497 s"
  "105465 a a"
private theorem range90to99LowPart143_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart143 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart144 : Tree := centroidTree%
  "116287 113643 a 115231 112399 a s 112151 110801 s a 106759 101197 a a"
private theorem range90to99LowPart144_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart144 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart142 : Tree := .split .s range90to99LowPart143 range90to99LowPart144
private theorem range90to99LowPart142_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart142 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart143_ok,range90to99LowPart144_ok⟩

private def range90to99LowPart140 : Tree := .split .s range90to99LowPart141 range90to99LowPart142
private theorem range90to99LowPart140_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart140 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart141_ok,range90to99LowPart142_ok⟩

private def range90to99LowPart2 : Tree := .split .a range90to99LowPart3 range90to99LowPart140
private theorem range90to99LowPart2_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart3_ok,range90to99LowPart140_ok⟩

private def range90to99LowPart0 : Tree := .split .s range90to99LowPart1 range90to99LowPart2
private theorem range90to99LowPart0_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart1_ok,range90to99LowPart2_ok⟩

private def range90to99LowPart146 : Tree := centroidTree%
  "67210737 79177 67200619 67210737 67205909 67207397 s a 67205909 67204381 s 67205909 67201353 s a a s s a"
private theorem range90to99LowPart146_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart146 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart147 : Tree := centroidTree%
  "67215195 67217075 s 67215195 67213357 s a 67214535 67210403 a s 67212963 67209591 s 67209583 a 97355 93131 a s a 100589 95631 a 98403 s 93445 0 s a s 67206177"
  "67202749 a 67200327 s 67199301 67195841 a 67191921 s a 83541 0 a s a"
private theorem range90to99LowPart147_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart147 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def range90to99LowPart145 : Tree := .split .s range90to99LowPart146 range90to99LowPart147
private theorem range90to99LowPart145_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowPart145 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart146_ok,range90to99LowPart147_ok⟩

def range90to99LowTree : Tree := .split .a range90to99LowPart0 range90to99LowPart145
private theorem range90to99LowTree_ok : accepts sharedFloor WideLog.register (1/8) range90to99Low range90to99LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨range90to99LowPart0_ok,range90to99LowPart145_ok⟩

theorem range90to99Low_checked : check sharedFloor WideLog.register (1/8) range90to99Low range90to99LowTree range90to99Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,range90to99LowTree_ok⟩

def range90to99Atlas : Atlas := .split 3 range90to99High range90to99HighTree (.low range90to99Low range90to99LowTree)
theorem range90to99_valid : range90to99Atlas.ValidWith (check sharedFloor WideLog.register) range90to99Range 1 := ⟨by decide +kernel,by decide +kernel,range90to99High_checked,by decide +kernel,range90to99Low_checked⟩

theorem range90to99_bound {n : ℕ} (hn : 90 ≤ n) (hN : n ≤ 99) {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound n p :=
  degreeBound_of_atlasWith _ (normalized WideLog.supports sharedFloor_supports) range90to99Range range90to99Atlas range90to99_valid (by decide +kernel) hn hN hp

end Borcea.FiniteExclusions.CriticalCover
