import Borcea.CentroidCriticalTable

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def band118Range : Range := ⟨118,124,55,13/4,23412/10000⟩

def band118High : Band := ⟨117,123,10494/10000,47705/10000⟩

private def band118HighPart1 : Tree := centroidTree%
  "101873"
private theorem band118HighPart1_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart4 : Tree := centroidTree%
  "118057"
private theorem band118HighPart4_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart7 : Tree := centroidTree%
  "124863"
private theorem band118HighPart7_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart9 : Tree := centroidTree%
  "2"
private theorem band118HighPart9_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart12 : Tree := centroidTree%
  "2 2 2 2 0 2 2 6 134345563 s a s r a 127179 r s a 0 r s"
private theorem band118HighPart12_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart13 : Tree := centroidTree%
  "126467 126467 125669 126069 0 126297 126045 a r s s a a 0 127255 127451 134345359 s 134345139 a 134345345 134345107 a s s 126863 134344931 126963 a s 134344899 126927"
  "a 127137 126891 a s s a r 0 126753 126507 a r 0 126717 126467 a r s 134344471 s 134344051 0 s a a s 134345071 r 113995 r"
private theorem band118HighPart13_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart11 : Tree := .split .a band118HighPart12 band118HighPart13
private theorem band118HighPart11_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart12_ok,band118HighPart13_ok⟩

private def band118HighPart18 : Tree := centroidTree%
  "2 6 0 2 134345765 s 134345549 a 134345753 134345521 a s r a 0 2 134345955 a r 0 134346155 134345933 a r s 0 134345727 134345495 a r 0 134345703"
  "134345467 a r s a s a"
private theorem band118HighPart18_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart18 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart20 : Tree := centroidTree%
  "2 0 2 1176931 a r 0 783815 1176955 a r s s 0 2 6 134346355 r 6 134346345 r s a 1832303 0 134346335 r 0 134346325 r s a"
  "s 1832331 0 134346315 r 0 134346305 r s a 0 136050073 r 0 136050085 r s 0 134346295 r 0 134346285 r s a s s r a"
private theorem band118HighPart20_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart20 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart21 : Tree := centroidTree%
  "0 134346135 134345909 a r 0 134346113 134345885 a r s 0 134346091 134345863 a r 0 134346069 134345839 a r s s 0 134345677 134345441 a r 134345701 s 134345677 s"
  "a"
private theorem band118HighPart21_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart21 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart19 : Tree := .split .a band118HighPart20 band118HighPart21
private theorem band118HighPart19_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart19 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart20_ok,band118HighPart21_ok⟩

private def band118HighPart17 : Tree := .split .s band118HighPart18 band118HighPart19
private theorem band118HighPart17_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart17 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart18_ok,band118HighPart19_ok⟩

private def band118HighPart22 : Tree := centroidTree%
  "134344857"
private theorem band118HighPart22_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart22 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart16 : Tree := .split .r band118HighPart17 band118HighPart22
private theorem band118HighPart16_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart16 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart17_ok,band118HighPart22_ok⟩

private def band118HighPart23 : Tree := centroidTree%
  "0"
private theorem band118HighPart23_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart23 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart15 : Tree := .split .r band118HighPart16 band118HighPart23
private theorem band118HighPart15_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart15 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart16_ok,band118HighPart23_ok⟩

private def band118HighPart24 : Tree := centroidTree%
  "0 134345315 134345077 a r 0 134345285 134345045 a r s 127129 r 0 134345257 127285 a r 134345283 s 127079 r s 134344891 134344859 s 134344857 r 134344827 s a 134344397"
  "0 a 134344521 r 0 134344449 r s a 113755 r 134345253 0 a 134344757 r 0 134344709 r s 0 134344377 r 0 134344307 r s a 0 r s"
private theorem band118HighPart24_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart24 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart14 : Tree := .split .a band118HighPart15 band118HighPart24
private theorem band118HighPart14_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart14 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart15_ok,band118HighPart24_ok⟩

private def band118HighPart10 : Tree := .split .s band118HighPart11 band118HighPart14
private theorem band118HighPart10_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart11_ok,band118HighPart14_ok⟩

private def band118HighPart8 : Tree := .split .a band118HighPart9 band118HighPart10
private theorem band118HighPart8_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart9_ok,band118HighPart10_ok⟩

private def band118HighPart6 : Tree := .split .s band118HighPart7 band118HighPart8
private theorem band118HighPart6_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart7_ok,band118HighPart8_ok⟩

private def band118HighPart26 : Tree := centroidTree%
  "121543 124863 123223 124341 123299 a 114105 r s a s 121543 122555 121495 a 114215 r 122227 121125 a 114105 r s s 119823 121217 s 120823 s a a"
private theorem band118HighPart26_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart26 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart28 : Tree := centroidTree%
  "125669 125907 s 125815 s 125495 a 0 134342861 r 0 134342755 r s 124921 s a 113995 r 124091 123011 a 113995 r 123843 122723 a 113867 r s a 122283"
  "120035 a a"
private theorem band118HighPart28_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart28 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart29 : Tree := centroidTree%
  "0 134343507 r 134343419 s 124709 a 113755 r 123593 122435 a 113755 r a 121655 119247 a a 134343329 134343241 s 134342225 a 134341071 134339875 a a 134338643 0 a 0"
  "a a 134331373 113645 113589 0 r s a 113645 113589 0 r s 113645 113589 0 r s a a 113645 134331317 86797 0 0 63591 0 s 63591 0 63525"
  "0 s a s a a a r r s a r s"
private theorem band118HighPart29_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart29 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart27 : Tree := .split .s band118HighPart28 band118HighPart29
private theorem band118HighPart27_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart27 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart28_ok,band118HighPart29_ok⟩

private def band118HighPart25 : Tree := .split .s band118HighPart26 band118HighPart27
private theorem band118HighPart25_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart25 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart26_ok,band118HighPart27_ok⟩

private def band118HighPart5 : Tree := .split .a band118HighPart6 band118HighPart25
private theorem band118HighPart5_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart6_ok,band118HighPart25_ok⟩

private def band118HighPart3 : Tree := .split .s band118HighPart4 band118HighPart5
private theorem band118HighPart3_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart4_ok,band118HighPart5_ok⟩

private def band118HighPart30 : Tree := centroidTree%
  "110485 118057 114381 116707 114717 a s a 67223245 113665 s 67220455 a a s 119603 117529 a 118647 116399 a s 116327 a 112083 107695 a a 118587 0 s 0"
  "a 0 a 134331723 134331483 134331373 134331317 86797 86749 63525 4 4 0 a a r r s r s 104429 0 s 0 a 0 a 0 a a s s"
  "r s s"
private theorem band118HighPart30_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart30 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118HighPart2 : Tree := .split .a band118HighPart3 band118HighPart30
private theorem band118HighPart2_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart3_ok,band118HighPart30_ok⟩

private def band118HighPart0 : Tree := .split .s band118HighPart1 band118HighPart2
private theorem band118HighPart0_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart1_ok,band118HighPart2_ok⟩

private def band118HighPart31 : Tree := centroidTree%
  "67210737 67219349 107847 104037 a s 67215217 67212095 a 67211175 s a 67210827 94685 s 67204607 a a 105439 98555 0 s 0 a s 96557 0 s a 0 0 a"
  "a s s"
private theorem band118HighPart31_ok : accepts sharedFloor WideLog.register (1) band118High band118HighPart31 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := by decide +kernel

def band118HighTree : Tree := .split .a band118HighPart0 band118HighPart31
private theorem band118HighTree_ok : accepts sharedFloor WideLog.register (1) band118High band118HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118HighPart0_ok,band118HighPart31_ok⟩

theorem band118High_checked : check sharedFloor WideLog.register (1) band118High band118HighTree band118Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band118HighTree_ok⟩

def band118Low : Band := ⟨117,123,23223/10000,47705/10000⟩

private def band118LowPart1 : Tree := centroidTree%
  "101873"
private theorem band118LowPart1_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart4 : Tree := centroidTree%
  "118057"
private theorem band118LowPart4_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart7 : Tree := centroidTree%
  "124863"
private theorem band118LowPart7_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart9 : Tree := centroidTree%
  "2"
private theorem band118LowPart9_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart12 : Tree := centroidTree%
  "2 2 2 2 2 2 1 6 134345563 s r s 2 6 134345563 s 134345577 r s r a a s a 122543 r s"
private theorem band118LowPart12_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart14 : Tree := centroidTree%
  "126467 126467 125669 126069 1 126297 126045 a r s 126069 126297 126045 a 126297 126045 a r s r s a a 125417 r"
private theorem band118LowPart14_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart15 : Tree := centroidTree%
  "127255 1 127451 134345359 s r 134345345 s 127451 134345359 s 134345373 r 134345345 s r 134345139 a s 126863 134344931 s 126863 134344931 s r 134344899 s 134344725 a a 1"
  "126753 126507 a r 1 126717 126467 a r s 126753 126507 a 126753 126507 a r 126717 126467 a 126717 126467 a r s r 134344471 s 134344051 126241 s a"
  "a 122543 r"
private theorem band118LowPart15_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart15 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart13 : Tree := .split .s band118LowPart14 band118LowPart15
private theorem band118LowPart13_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart14_ok,band118LowPart15_ok⟩

private def band118LowPart11 : Tree := .split .a band118LowPart12 band118LowPart13
private theorem band118LowPart11_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart12_ok,band118LowPart13_ok⟩

private def band118LowPart18 : Tree := centroidTree%
  "2 6 1 2 134345765 s r 134345753 s 134345549 a a 1 2 134345955 a r 1 134346155 134345933 a r s 1 134345727 134345495 a r 1 134345703 134345467 a"
  "r s a s 6 2 134345765 s 127227 r 134345753 s 134345549 a a 2 134345955 a 125819 r 134346155 134345933 a 125117 r s 134345727 134345495 a 125819 r 134345703"
  "134345467 a 125117 r s a s r a 119615 r"
private theorem band118LowPart18_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart18 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart23 : Tree := centroidTree%
  "2"
private theorem band118LowPart23_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart23 ⟨⟨7/32,63/256⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart25 : Tree := centroidTree%
  "1832303"
private theorem band118LowPart25_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart25 ⟨⟨63/256,133/512⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart27 : Tree := centroidTree%
  "2356511"
private theorem band118LowPart27_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart27 ⟨⟨133/512,273/1024⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart30 : Tree := centroidTree%
  "6 2 6 2 1 a r s r 6 6 2618569 1 a r 6 2618577 1 a r s r s 2 2 1 a 2 1 a r s"
  "2 2 3011911 a 2 3011911 a r s r 2618569 1 a 2618569 1 a r 2618577 1 a 2618577 1 a r s 2618569 3011919 a 2618569 3011919 a r"
  "2618577 3011927 a 2618577 3011927 a r s r s r"
private theorem band118LowPart30_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart30 ⟨⟨273/1024,35/128⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart32 : Tree := centroidTree%
  "0 6 2618585 1 a r 6 2618593 1 a r s r 0 6 2618601 1 a r 6 2618609 1 a r s r s"
private theorem band118LowPart32_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart32 ⟨⟨273/1024,35/128⟩,⟨0,1/8⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart33 : Tree := centroidTree%
  "2618585 1 a 2618585 1 a r 2618593 1 a 2618593 1 a r s 2618585 3011935 a 2618585 3011935 a r 2618593 3011945 a 2618593 3011945 a r s r 2618601"
  "1 a 2618601 1 a r 2618609 1 a 2618609 1 a r s 2618601 3011953 a 2618601 3011953 a r 2618609 3011961 a 134346187 r s r s"
private theorem band118LowPart33_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart33 ⟨⟨273/1024,35/128⟩,⟨1/8,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart31 : Tree := .split .r band118LowPart32 band118LowPart33
private theorem band118LowPart31_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart31 ⟨⟨273/1024,35/128⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart32_ok,band118LowPart33_ok⟩

private def band118LowPart29 : Tree := .split .s band118LowPart30 band118LowPart31
private theorem band118LowPart29_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart29 ⟨⟨273/1024,35/128⟩,⟨0,1/4⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart30_ok,band118LowPart31_ok⟩

private def band118LowPart34 : Tree := centroidTree%
  "2 137229747 s 127343 r 137229763 s 124411 r 134346203 s"
private theorem band118LowPart34_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart34 ⟨⟨273/1024,35/128⟩,⟨1/4,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart28 : Tree := .split .r band118LowPart29 band118LowPart34
private theorem band118LowPart28_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart28 ⟨⟨273/1024,35/128⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart29_ok,band118LowPart34_ok⟩

private def band118LowPart26 : Tree := .split .a band118LowPart27 band118LowPart28
private theorem band118LowPart26_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart26 ⟨⟨133/512,35/128⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart27_ok,band118LowPart28_ok⟩

private def band118LowPart24 : Tree := .split .a band118LowPart25 band118LowPart26
private theorem band118LowPart24_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart24 ⟨⟨63/256,35/128⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart25_ok,band118LowPart26_ok⟩

private def band118LowPart22 : Tree := .split .a band118LowPart23 band118LowPart24
private theorem band118LowPart22_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart22 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart23_ok,band118LowPart24_ok⟩

private def band118LowPart35 : Tree := centroidTree%
  "1 134346135 134345909 a r 1 134346113 134345885 a r s 134346135 134345909 a 124411 r 134346157 s r 1 134345677 134345441 a r 134345701 s 134345677 134345441 a 124411 r 134345701"
  "s r a"
private theorem band118LowPart35_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart35 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart21 : Tree := .split .a band118LowPart22 band118LowPart35
private theorem band118LowPart21_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart21 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart22_ok,band118LowPart35_ok⟩

private def band118LowPart39 : Tree := centroidTree%
  "1177311"
private theorem band118LowPart39_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart39 ⟨⟨7/32,63/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart41 : Tree := centroidTree%
  "1832357"
private theorem band118LowPart41_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart41 ⟨⟨63/256,133/512⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart43 : Tree := centroidTree%
  "2356571"
private theorem band118LowPart43_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart43 ⟨⟨133/512,273/1024⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart45 : Tree := centroidTree%
  "0 0 2618617 1 a r 0 2618625 1 a r s r 0 0 2618633 1 a r 0 s r s 2618617 1 a 2618617 1 a r 2618625 1"
  "a 2618625 1 a r s 2618617 3011969 a 134346181 r 2618625 128381 a 134346177 r s r 2618633 1 a 2618633 1 a r 2618641 1 a 2618641 1 a r"
  "s 2618633 128327 a 134346171 r 2618641 128279 a 134346167 r s r s r"
private theorem band118LowPart45_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart45 ⟨⟨273/1024,35/128⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart46 : Tree := centroidTree%
  "0 2618649 1 a 2618649 1 a r 0 2618657 1 a r s 134346161 r 0 2618665 1 a r 0 s 134346151 r s r"
private theorem band118LowPart46_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart46 ⟨⟨273/1024,35/128⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart44 : Tree := .split .s band118LowPart45 band118LowPart46
private theorem band118LowPart44_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart44 ⟨⟨273/1024,35/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart45_ok,band118LowPart46_ok⟩

private def band118LowPart42 : Tree := .split .a band118LowPart43 band118LowPart44
private theorem band118LowPart42_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart42 ⟨⟨133/512,35/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart43_ok,band118LowPart44_ok⟩

private def band118LowPart40 : Tree := .split .a band118LowPart41 band118LowPart42
private theorem band118LowPart40_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart40 ⟨⟨63/256,35/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart41_ok,band118LowPart42_ok⟩

private def band118LowPart38 : Tree := .split .a band118LowPart39 band118LowPart40
private theorem band118LowPart38_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart38 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart39_ok,band118LowPart40_ok⟩

private def band118LowPart47 : Tree := centroidTree%
  "128311"
private theorem band118LowPart47_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart47 ⟨⟨7/32,35/128⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart37 : Tree := .split .r band118LowPart38 band118LowPart47
private theorem band118LowPart37_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart37 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart38_ok,band118LowPart47_ok⟩

private def band118LowPart48 : Tree := centroidTree%
  "1 134346091 134345863 a r 134346115 s 134346039 r 134345677 a"
private theorem band118LowPart48_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart48 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart36 : Tree := .split .a band118LowPart37 band118LowPart48
private theorem band118LowPart36_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart36 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart37_ok,band118LowPart48_ok⟩

private def band118LowPart20 : Tree := .split .s band118LowPart21 band118LowPart36
private theorem band118LowPart20_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart20 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart21_ok,band118LowPart36_ok⟩

private def band118LowPart49 : Tree := centroidTree%
  "116615"
private theorem band118LowPart49_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart49 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart19 : Tree := .split .r band118LowPart20 band118LowPart49
private theorem band118LowPart19_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart19 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart20_ok,band118LowPart49_ok⟩

private def band118LowPart17 : Tree := .split .s band118LowPart18 band118LowPart19
private theorem band118LowPart17_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart17 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart18_ok,band118LowPart19_ok⟩

private def band118LowPart51 : Tree := centroidTree%
  "1 134345315 134345077 a r 1 134345285 127317 a r s 134345315 134345077 a 127227 r 134345285 127317 a 126533 r s r 1 134345257 127285 a r 134345283 s 134345257 127285"
  "a 125819 r 134345283 s r s 119615 r 134344891 134344827 s 119615 r a 134344397 1 a 134344397 126159 a r 1 126595 126077 a r s 119615 r a"
private theorem band118LowPart51_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart51 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart52 : Tree := centroidTree%
  "134345253 1 a 134345253 134344761 a r 134345197 1 a 134345303 r s 116615 r 1 126523 125995 a r 134344307 s 116615 r a"
private theorem band118LowPart52_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart52 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart50 : Tree := .split .s band118LowPart51 band118LowPart52
private theorem band118LowPart50_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart50 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart51_ok,band118LowPart52_ok⟩

private def band118LowPart16 : Tree := .split .a band118LowPart17 band118LowPart50
private theorem band118LowPart16_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart16 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart17_ok,band118LowPart50_ok⟩

private def band118LowPart10 : Tree := .split .s band118LowPart11 band118LowPart16
private theorem band118LowPart10_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart11_ok,band118LowPart16_ok⟩

private def band118LowPart8 : Tree := .split .a band118LowPart9 band118LowPart10
private theorem band118LowPart8_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart9_ok,band118LowPart10_ok⟩

private def band118LowPart6 : Tree := .split .s band118LowPart7 band118LowPart8
private theorem band118LowPart6_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart7_ok,band118LowPart8_ok⟩

private def band118LowPart54 : Tree := centroidTree%
  "121543 124863 123223 124341 123299 a 134342377 r s a s 121543 122555 121495 a 122555 121495 a r 122227 121125 a 134340325 r s s 119823 121217 s 120823 s a"
  "a"
private theorem band118LowPart54_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart54 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart55 : Tree := centroidTree%
  "125669 125907 s 125417 r 125815 s 125633 s 125495 a 1 124979 124455 a r 1 124871 124337 a r s 134342861 r 124921 s 124709 s a 124091 123011 a"
  "134342139 r 123843 122723 a 122543 r s 123593 122435 a 119615 r 123343 122147 a 116615 r s s a 122283 120035 a 121655 119247 a s a"
private theorem band118LowPart55_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart55 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart53 : Tree := .split .s band118LowPart54 band118LowPart55
private theorem band118LowPart53_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart53 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart54_ok,band118LowPart55_ok⟩

private def band118LowPart5 : Tree := .split .a band118LowPart6 band118LowPart53
private theorem band118LowPart5_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart6_ok,band118LowPart53_ok⟩

private def band118LowPart3 : Tree := .split .s band118LowPart4 band118LowPart5
private theorem band118LowPart3_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart4_ok,band118LowPart5_ok⟩

private def band118LowPart56 : Tree := centroidTree%
  "110485 118057 114381 116707 114717 a s a s 110485 67223245 113665 s 67220455 a s a 119603 117529 a 118647 116399 a s 118587 s 116327 113869 s a 112083 107695"
  "a 111035 s a s"
private theorem band118LowPart56_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart56 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band118LowPart2 : Tree := .split .a band118LowPart3 band118LowPart56
private theorem band118LowPart2_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart3_ok,band118LowPart56_ok⟩

private def band118LowPart0 : Tree := .split .s band118LowPart1 band118LowPart2
private theorem band118LowPart0_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart1_ok,band118LowPart2_ok⟩

private def band118LowPart57 : Tree := centroidTree%
  "67210737 67219349 107847 104037 a s 67215217 67212095 a 67211175 s a 105439 96557 a s 67210827 94685 s 67204607 a 87407 0 a s a s"
private theorem band118LowPart57_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowPart57 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := by decide +kernel

def band118LowTree : Tree := .split .a band118LowPart0 band118LowPart57
private theorem band118LowTree_ok : accepts sharedFloor WideLog.register (1/32) band118Low band118LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band118LowPart0_ok,band118LowPart57_ok⟩

theorem band118Low_checked : check sharedFloor WideLog.register (1/32) band118Low band118LowTree band118Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band118LowTree_ok⟩

def band118Atlas : Atlas := .split 5 band118High band118HighTree (.low band118Low band118LowTree)

theorem band118_valid : band118Atlas.ValidWith (check sharedFloor WideLog.register) band118Range 1 := by
  exact ⟨by decide +kernel,by decide +kernel,band118High_checked,by decide +kernel,band118Low_checked⟩

end Borcea.FiniteExclusions.CriticalCover
