import Borcea.CentroidCriticalTable

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def band110Range : Range := ⟨110,117,54,13/4,23173/10000⟩

def band110High : Band := ⟨109,116,10529/10000,46986/10000⟩

private def band110HighPart1 : Tree := centroidTree%
  "101873"
private theorem band110HighPart1_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart4 : Tree := centroidTree%
  "118057"
private theorem band110HighPart4_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart7 : Tree := centroidTree%
  "124863"
private theorem band110HighPart7_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart9 : Tree := centroidTree%
  "2"
private theorem band110HighPart9_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart12 : Tree := centroidTree%
  "2 2 2 2 2 0 2 2 0 134345563 r s a r s a 127195 r s a 0 r s"
private theorem band110HighPart12_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart13 : Tree := centroidTree%
  "126467 125669 126467 126069 0 126297 126045 a r s a s a 0 6 6 2 134344983 a s 126863 134344931 134344691 a s a 134345373 134345139 a 134345345 134345107 a"
  "s 134344899 134344655 a 134344865 134344619 a s a s r r 0 134344481 126507 a r 0 134344445 126467 a r s 0 126679 126427 a r 134344433 s s 134344051"
  "134344009 s 0 s a a s 134345103 r 114031 r"
private theorem band110HighPart13_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart11 : Tree := .split .a band110HighPart12 band110HighPart13
private theorem band110HighPart11_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart12_ok,band110HighPart13_ok⟩

private def band110HighPart18 : Tree := centroidTree%
  "2 2 0 6 0 134345549 r 134345535 s a 0 134345753 r 134345741 s 134345521 a s r a 0 2 0 134345955 r 134345943 s a 2 0 134346145 r"
  "s 134345933 a s r 0 134345727 134345495 a r 0 134345703 134345467 a r s a s a"
private theorem band110HighPart18_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart18 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart20 : Tree := centroidTree%
  "2 2 0 2 1045823 a r s s 0 1438953 2 6 136574323 r s 0 136574339 r 0 136574353 r s s 0 136574369 r 0 136574385 r s 0"
  "136574399 r 0 136574415 r s s s a r a"
private theorem band110HighPart20_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart20 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart21 : Tree := centroidTree%
  "0 134346135 134346123 s 134345909 a 134346113 134345885 a s r 0 134346091 134345863 a r 0 134346069 134345839 a r s s 0 134345677 134345441 a r 0 134345653 134345413 a"
  "r s 134345677 134345653 s s a"
private theorem band110HighPart21_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart21 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart19 : Tree := .split .a band110HighPart20 band110HighPart21
private theorem band110HighPart19_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart19 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart20_ok,band110HighPart21_ok⟩

private def band110HighPart17 : Tree := .split .s band110HighPart18 band110HighPart19
private theorem band110HighPart17_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart17 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart18_ok,band110HighPart19_ok⟩

private def band110HighPart22 : Tree := centroidTree%
  "134344873"
private theorem band110HighPart22_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart22 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart16 : Tree := .split .r band110HighPart17 band110HighPart22
private theorem band110HighPart16_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart16 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart17_ok,band110HighPart22_ok⟩

private def band110HighPart23 : Tree := centroidTree%
  "0"
private theorem band110HighPart23_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart23 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart15 : Tree := .split .r band110HighPart16 band110HighPart23
private theorem band110HighPart15_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart15 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart16_ok,band110HighPart23_ok⟩

private def band110HighPart24 : Tree := centroidTree%
  "0 134345315 134345077 a r 0 134345285 134345045 a r s 0 134345257 134345013 a r 0 134345227 134344983 a r s s 0 134344833 134344585 a r 134344859 s 134344827 s"
  "a 134344397 0 a 0 s a 134344873 r 113775 r 134345253 134344757 r 0 134344709 r s 134344761 134344695 s a 0 134344377 r 0 134344307 r s a 0 r"
  "s"
private theorem band110HighPart24_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart24 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart14 : Tree := .split .a band110HighPart15 band110HighPart24
private theorem band110HighPart14_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart14 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart15_ok,band110HighPart24_ok⟩

private def band110HighPart10 : Tree := .split .s band110HighPart11 band110HighPart14
private theorem band110HighPart10_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart11_ok,band110HighPart14_ok⟩

private def band110HighPart8 : Tree := .split .a band110HighPart9 band110HighPart10
private theorem band110HighPart8_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart9_ok,band110HighPart10_ok⟩

private def band110HighPart6 : Tree := .split .s band110HighPart7 band110HighPart8
private theorem band110HighPart6_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart7_ok,band110HighPart8_ok⟩

private def band110HighPart26 : Tree := centroidTree%
  "121543 123223 124863 124049 1 134342591 r s a 124049 0 134341945 r s 123299 a a 114143 r s s 121543 122555 121495 a 114271 r 122227 121125 a 114143 r"
  "s s 119823 120821 119759 a 114399 r s 120823 s a a"
private theorem band110HighPart26_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart26 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart28 : Tree := centroidTree%
  "125669 134343635 0 s 134343635 r s 134343543 s 0 134343223 r 125395 s 125295 s a 0 134342861 r 0 134342755 r s 0 134342649 r 134342543 s s a 124091"
  "123011 a 123843 122723 a s a 114031 r 121899 120757 a 114031 r 121969 s 120035 a a"
private theorem band110HighPart28_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart28 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart29 : Tree := centroidTree%
  "0 134343507 r 134343419 s 134342437 a 113775 r 123593 122435 a 113775 r a 121655 113775 r 119247 a a 134343329 134343241 s 134342225 a 134341071 134339875 a a 134338643 0"
  "a 0 a a 134331373 113645 113589 0 r s a 113645 113589 0 r s 113645 113589 0 r s a a 113645 134331317 86797 0 0 63591 0 s 63591"
  "0 63525 0 s a s a a a r r s a r s"
private theorem band110HighPart29_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart29 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart27 : Tree := .split .s band110HighPart28 band110HighPart29
private theorem band110HighPart27_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart27 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart28_ok,band110HighPart29_ok⟩

private def band110HighPart25 : Tree := .split .s band110HighPart26 band110HighPart27
private theorem band110HighPart25_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart25 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart26_ok,band110HighPart27_ok⟩

private def band110HighPart5 : Tree := .split .a band110HighPart6 band110HighPart25
private theorem band110HighPart5_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart6_ok,band110HighPart25_ok⟩

private def band110HighPart3 : Tree := .split .s band110HighPart4 band110HighPart5
private theorem band110HighPart3_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart4_ok,band110HighPart5_ok⟩

private def band110HighPart30 : Tree := centroidTree%
  "110485 118057 114381 116707 114717 a s a 67223245 67222529 s 67220455 a a s 119603 117529 a 118647 116399 a s 115401 113229 a 115097 s a 112083 107695 a a"
  "117691 0 a 0 s 0 a 0 a 134331759 134331503 134331373 134331317 86797 86749 63525 4 4 0 a a r r s r s 104429 0 s 0 a 0"
  "a 0 a a s s r s s"
private theorem band110HighPart30_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart30 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110HighPart2 : Tree := .split .a band110HighPart3 band110HighPart30
private theorem band110HighPart2_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart3_ok,band110HighPart30_ok⟩

private def band110HighPart0 : Tree := .split .s band110HighPart1 band110HighPart2
private theorem band110HighPart0_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart1_ok,band110HighPart2_ok⟩

private def band110HighPart31 : Tree := centroidTree%
  "67210737 79177 67210737 67200619 67210737 67209521 a s a s a 67219349 67218309 a 107847 104037 a s 67215217 67212095 a 67211175 s a 67210827 94685 s 67204607 86911 s a a"
  "105439 98555 0 s 0 a s 96557 0 s a 0 0 a a s s"
private theorem band110HighPart31_ok : accepts sharedFloor WideLog.register (1) band110High band110HighPart31 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := by decide +kernel

def band110HighTree : Tree := .split .a band110HighPart0 band110HighPart31
private theorem band110HighTree_ok : accepts sharedFloor WideLog.register (1) band110High band110HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110HighPart0_ok,band110HighPart31_ok⟩

theorem band110High_checked : check sharedFloor WideLog.register (1) band110High band110HighTree band110Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band110HighTree_ok⟩

def band110Low : Band := ⟨109,116,22975/10000,46986/10000⟩

private def band110LowPart1 : Tree := centroidTree%
  "101873"
private theorem band110LowPart1_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart4 : Tree := centroidTree%
  "118057"
private theorem band110LowPart4_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart7 : Tree := centroidTree%
  "124863"
private theorem band110LowPart7_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart9 : Tree := centroidTree%
  "2"
private theorem band110LowPart9_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart12 : Tree := centroidTree%
  "2 2 2 2 2 2 1 2 1 2 134345421 a r s r s 2 2 2 134345421 a 2 134345421 a r s 134345531 r s r a a"
  "s a 122389 r s"
private theorem band110LowPart12_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart14 : Tree := centroidTree%
  "126467 125669 126467 126069 1 126297 126045 a r s 126069 126297 126045 a 126297 126045 a r s r a s a 125201 r"
private theorem band110LowPart14_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart18 : Tree := centroidTree%
  "126863 2 1 127059 1 127255 134344983 a r s r a 1 134344931 134344691 a r a s 2 6 127059 127255 134344983 a 127255 134344983 a r s 127059 134344983"
  "s r s a 126863 134344931 134344691 a 134344931 134344691 a r s a r"
private theorem band110LowPart18_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart18 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart19 : Tree := centroidTree%
  "1 6 1 6 134345213 a r s r 134345345 s 134345139 134345107 s a 1 134344899 134344655 a r 1 134344865 134344619 a r s a 6 6 134345213 a 6"
  "134345213 a r s 134345373 r 134345345 s 134345139 134345107 s a 134344899 134344655 a 134344957 r 134344865 134344619 a 134344925 r s a r"
private theorem band110LowPart19_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart19 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart17 : Tree := .split .s band110LowPart18 band110LowPart19
private theorem band110LowPart17_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart17 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart18_ok,band110LowPart19_ok⟩

private def band110LowPart20 : Tree := centroidTree%
  "1 134344481 126507 a r 1 134344445 126467 a r s 134344481 126507 a 134344481 126507 a r 134344445 126467 a 134344445 126467 a r s r 1 126679 126427 a r"
  "134344433 s 126679 126427 a 134344471 r 134344433 s r s 134344051 134344009 s 134344051 134344009 s r 134343969 s a"
private theorem band110LowPart20_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart20 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart16 : Tree := .split .a band110LowPart17 band110LowPart20
private theorem band110LowPart16_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart16 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart17_ok,band110LowPart20_ok⟩

private def band110LowPart21 : Tree := centroidTree%
  "122389"
private theorem band110LowPart21_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart21 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart15 : Tree := .split .r band110LowPart16 band110LowPart21
private theorem band110LowPart15_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart15 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart16_ok,band110LowPart21_ok⟩

private def band110LowPart13 : Tree := .split .s band110LowPart14 band110LowPart15
private theorem band110LowPart13_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart14_ok,band110LowPart15_ok⟩

private def band110LowPart11 : Tree := .split .a band110LowPart12 band110LowPart13
private theorem band110LowPart11_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart12_ok,band110LowPart13_ok⟩

private def band110LowPart26 : Tree := centroidTree%
  "2"
private theorem band110LowPart26_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart26 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart28 : Tree := centroidTree%
  "2 6 1 1 2 134345613 a r 134345741 s r s 1 134345549 134345535 s r 134345521 s a a 2 1 2 134346145 s r s 1 1 2 134345819"
  "a r 134345943 s r 134345933 s a 1 134345727 134345495 a r 1 134345703 134345467 a r s a s"
private theorem band110LowPart28_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart28 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart29 : Tree := centroidTree%
  "2 6 2 134345613 a 2 134345613 a r 134345741 s 126433 r s 134345549 134345535 s 127129 r 134345521 s a a 2 2 134346145 s 125049 r s 2 134345819"
  "a 134345955 r 134345943 s 125751 r 134345933 s a 134345727 134345495 a 125751 r 134345703 134345467 a 125049 r s a s"
private theorem band110LowPart29_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart29 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart27 : Tree := .split .r band110LowPart28 band110LowPart29
private theorem band110LowPart27_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart27 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart28_ok,band110LowPart29_ok⟩

private def band110LowPart25 : Tree := .split .a band110LowPart26 band110LowPart27
private theorem band110LowPart25_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart25 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart26_ok,band110LowPart27_ok⟩

private def band110LowPart30 : Tree := centroidTree%
  "119509"
private theorem band110LowPart30_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart30 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart24 : Tree := .split .r band110LowPart25 band110LowPart30
private theorem band110LowPart24_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart24 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart25_ok,band110LowPart30_ok⟩

private def band110LowPart34 : Tree := centroidTree%
  "1046177"
private theorem band110LowPart34_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart34 ⟨⟨7/32,63/256⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart36 : Tree := centroidTree%
  "1438953"
private theorem band110LowPart36_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart36 ⟨⟨63/256,133/512⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart38 : Tree := centroidTree%
  "2 6 2 2356383 a r s 2 2 2356383 a 2 2356383 a r s r 0 1831965 2356399 a r 0 1831981 2356415 a r s 1831965 2356399 a 1831965"
  "2356399 a r 1831981 2356415 a 1831981 2356415 a r s r s 2 136574323 s 124359 r 136574353 s r"
private theorem band110LowPart38_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart38 ⟨⟨133/512,35/128⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart39 : Tree := centroidTree%
  "0 1831995 2356431 a r 0 1832011 2356447 a r s 1831995 2356431 a 1831995 2356431 a r 1832011 2356447 a 1832011 2356447 a r s r 0 1832025 2356463 a 1832025"
  "2356463 a r 1832041 2356479 a 136574415 r s r s 128295 r"
private theorem band110LowPart39_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart39 ⟨⟨133/512,35/128⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart37 : Tree := .split .s band110LowPart38 band110LowPart39
private theorem band110LowPart37_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart37 ⟨⟨133/512,35/128⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart38_ok,band110LowPart39_ok⟩

private def band110LowPart35 : Tree := .split .a band110LowPart36 band110LowPart37
private theorem band110LowPart35_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart35 ⟨⟨63/256,35/128⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart36_ok,band110LowPart37_ok⟩

private def band110LowPart33 : Tree := .split .a band110LowPart34 band110LowPart35
private theorem band110LowPart33_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart33 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart34_ok,band110LowPart35_ok⟩

private def band110LowPart40 : Tree := centroidTree%
  "1 134346135 134345909 a r 1 134346113 134345885 a r s 134346135 134345909 a 124359 r 134346157 s r 1 134346091 134345863 a r 134346115 s 134346023 r s 1 134345677 134345441"
  "a r 134345701 s 134345677 134345441 a 124359 r 134345701 s r 134345677 s a"
private theorem band110LowPart40_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart40 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart32 : Tree := .split .a band110LowPart33 band110LowPart40
private theorem band110LowPart32_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart32 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart33_ok,band110LowPart40_ok⟩

private def band110LowPart41 : Tree := centroidTree%
  "116561"
private theorem band110LowPart41_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart41 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart31 : Tree := .split .r band110LowPart32 band110LowPart41
private theorem band110LowPart31_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart31 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart32_ok,band110LowPart41_ok⟩

private def band110LowPart23 : Tree := .split .s band110LowPart24 band110LowPart31
private theorem band110LowPart23_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart23 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart24_ok,band110LowPart31_ok⟩

private def band110LowPart43 : Tree := centroidTree%
  "1 134345315 134345077 a r 1 134345285 134345045 a r s 134345315 134345077 a 127129 r 134345285 134345045 a 126433 r s r 1 134345257 134345013 a r 134345283 s 134345257 134345013"
  "a 125751 r 134345283 s r s 119509 r 1 134344833 126857 a r 134344859 s 134344833 126857 a 134344857 r 134344859 s r 134344827 s 119509 r a 134344397 1 a"
  "134344397 126159 a r 1 134344323 126077 a r s 119509 r a"
private theorem band110LowPart43_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart43 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart44 : Tree := centroidTree%
  "134345253 1 a 134345253 134344761 a r 134345197 1 a 134345303 r s 116561 r 1 134344251 125995 a r 134344307 s 116561 r a"
private theorem band110LowPart44_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart44 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart42 : Tree := .split .s band110LowPart43 band110LowPart44
private theorem band110LowPart42_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart42 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart43_ok,band110LowPart44_ok⟩

private def band110LowPart22 : Tree := .split .a band110LowPart23 band110LowPart42
private theorem band110LowPart22_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart22 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart23_ok,band110LowPart42_ok⟩

private def band110LowPart10 : Tree := .split .s band110LowPart11 band110LowPart22
private theorem band110LowPart10_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart11_ok,band110LowPart22_ok⟩

private def band110LowPart8 : Tree := .split .a band110LowPart9 band110LowPart10
private theorem band110LowPart8_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart9_ok,band110LowPart10_ok⟩

private def band110LowPart6 : Tree := .split .s band110LowPart7 band110LowPart8
private theorem band110LowPart6_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart7_ok,band110LowPart8_ok⟩

private def band110LowPart46 : Tree := centroidTree%
  "121543 123223 124863 124049 1 124863 124573 a r s 134342591 r a s 123223 124049 1 124047 123513 a r s 134342069 r s 123223 123299 s a a s 121543"
  "122555 121495 a 122555 121495 a r 122227 121125 a 134340325 r s s 119823 120821 119759 a 120821 119759 a r s 120823 s a a"
private theorem band110LowPart46_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart46 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart49 : Tree := centroidTree%
  "125669 134343635 1 s 134343635 134343589 s r s 125201 r 125815 s 1 125267 125445 s r 125395 s 125201 r 125295 s a 1 124979 124455 a r 1 124871"
  "124337 a r s 134342861 r 1 124763 124219 a r 134342543 s 122389 r s a 124091 123011 a 134342139 r 123843 122723 a 122389 r s a"
private theorem band110LowPart49_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart49 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart50 : Tree := centroidTree%
  "1 125633 125095 a r 134343419 s 119509 r 134343329 s 124709 124497 s a 123593 122435 a 119509 r 123343 122147 a 116561 r s a"
private theorem band110LowPart50_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart50 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart48 : Tree := .split .s band110LowPart49 band110LowPart50
private theorem band110LowPart48_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart48 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart49_ok,band110LowPart50_ok⟩

private def band110LowPart51 : Tree := centroidTree%
  "121899 120757 a 134340011 r 121969 s 121655 s 120035 a"
private theorem band110LowPart51_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart51 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart47 : Tree := .split .a band110LowPart48 band110LowPart51
private theorem band110LowPart47_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart47 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart48_ok,band110LowPart51_ok⟩

private def band110LowPart45 : Tree := .split .s band110LowPart46 band110LowPart47
private theorem band110LowPart45_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart45 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart46_ok,band110LowPart47_ok⟩

private def band110LowPart5 : Tree := .split .a band110LowPart6 band110LowPart45
private theorem band110LowPart5_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart6_ok,band110LowPart45_ok⟩

private def band110LowPart3 : Tree := .split .s band110LowPart4 band110LowPart5
private theorem band110LowPart3_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart4_ok,band110LowPart5_ok⟩

private def band110LowPart52 : Tree := centroidTree%
  "110485 118057 114381 116707 114717 a s a s 110485 67223245 67222529 s 67220455 a s a 119603 117529 a 118647 116399 a s 117691 115271 a 117695 s s 115401 113229"
  "a 115097 s 113869 s a 112083 107695 a 108917 103797 a s a s"
private theorem band110LowPart52_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart52 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band110LowPart2 : Tree := .split .a band110LowPart3 band110LowPart52
private theorem band110LowPart2_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart3_ok,band110LowPart52_ok⟩

private def band110LowPart0 : Tree := .split .s band110LowPart1 band110LowPart2
private theorem band110LowPart0_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart1_ok,band110LowPart2_ok⟩

private def band110LowPart53 : Tree := centroidTree%
  "67210737 79177 67210737 67200619 67210737 67209521 a s a s a 67219349 67218309 a 67215217 67212095 a a 107847 104037 a 67211175 a s 105439 101165 s 96557 a s 67210827 94685"
  "s 67204607 86911 s a 87407 0 a s a s"
private theorem band110LowPart53_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowPart53 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := by decide +kernel

def band110LowTree : Tree := .split .a band110LowPart0 band110LowPart53
private theorem band110LowTree_ok : accepts sharedFloor WideLog.register (1/32) band110Low band110LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band110LowPart0_ok,band110LowPart53_ok⟩

theorem band110Low_checked : check sharedFloor WideLog.register (1/32) band110Low band110LowTree band110Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band110LowTree_ok⟩

def band110Atlas : Atlas := .split 5 band110High band110HighTree (.low band110Low band110LowTree)

theorem band110_valid : band110Atlas.ValidWith (check sharedFloor WideLog.register) band110Range 1 := by
  exact ⟨by decide +kernel,by decide +kernel,band110High_checked,by decide +kernel,band110Low_checked⟩

end Borcea.FiniteExclusions.CriticalCover
