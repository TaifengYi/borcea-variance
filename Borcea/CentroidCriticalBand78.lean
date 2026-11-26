import Borcea.CentroidCriticalTable

namespace Borcea.FiniteExclusions.CriticalCover
open CentroidCover SignedCover FiniteCells SharpLog

set_option maxRecDepth 220000
set_option maxHeartbeats 0

def band78Range : Range := ⟨78,89,50,7/2,22081/10000⟩

def band78High : Band := ⟨77,88,10220/10000,43544/10000⟩

private def band78HighPart1 : Tree := centroidTree%
  "101873"
private theorem band78HighPart1_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart4 : Tree := centroidTree%
  "118057"
private theorem band78HighPart4_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart7 : Tree := centroidTree%
  "0 0 0 123223 124863 113793 r s a s a"
private theorem band78HighPart7_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart10 : Tree := centroidTree%
  "2"
private theorem band78HighPart10_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart10 ⟨⟨0,7/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart14 : Tree := centroidTree%
  "2 2 2 2 0 2 0 6 2 0 134345023 r 0 134345015 r s a s 6 0 134345129 r s 0 134345007 r 0 134344999 r s a 0"
  "134345121 r 0 134345113 r s 0 134344991 r 0 134344983 r s a s s r a r a s a s"
private theorem band78HighPart14_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart14 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart17 : Tree := centroidTree%
  "2"
private theorem band78HighPart17_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart17 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart19 : Tree := centroidTree%
  "0"
private theorem band78HighPart19_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart19 ⟨⟨35/128,21/64⟩,⟨0,1/8⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart22 : Tree := centroidTree%
  "2 2 0 2 2 6 134345203 r 0 134345215 r s a s r a s"
private theorem band78HighPart22_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart22 ⟨⟨35/128,77/256⟩,⟨1/8,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart24 : Tree := centroidTree%
  "0"
private theorem band78HighPart24_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart24 ⟨⟨77/256,21/64⟩,⟨1/8,3/16⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart26 : Tree := centroidTree%
  "2 0 134345153 r 0 134345167 r s a 2 0 134345175 r s 0 134345179 r 0 134345193 r s a s 0 134345187 r 0 134345201 r s 0 134345205"
  "r 0 134345197 r s a 0 134345213 r 0 134345225 r s 0 134345191 r 134345183 s a s s"
private theorem band78HighPart26_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart26 ⟨⟨77/256,161/512⟩,⟨3/16,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart27 : Tree := centroidTree%
  "0 134345105 r 0 134345097 r s 0 134344975 r 0 134344967 r s a 0 134345089 r 0 134345083 r s 134344959 a s 0 134345075 r 134345067 s 134344943 a"
  "134345059 134344927 a s s"
private theorem band78HighPart27_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart27 ⟨⟨161/512,21/64⟩,⟨3/16,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart25 : Tree := .split .a band78HighPart26 band78HighPart27
private theorem band78HighPart25_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart25 ⟨⟨77/256,21/64⟩,⟨3/16,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart26_ok,band78HighPart27_ok⟩

private def band78HighPart23 : Tree := .split .r band78HighPart24 band78HighPart25
private theorem band78HighPart23_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart23 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart24_ok,band78HighPart25_ok⟩

private def band78HighPart21 : Tree := .split .a band78HighPart22 band78HighPart23
private theorem band78HighPart21_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart21 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart22_ok,band78HighPart23_ok⟩

private def band78HighPart29 : Tree := centroidTree%
  "0 2 2 6 134345269 r 6 134345281 r s a 2 6 134345311 r s 0 134345291 r 134345303 s a s s 2 6 134345233 r s 0 134345227 r"
  "0 134345239 r s a 0 134345245 r 0 134345257 r s 0 134345251 r 134345261 s a s 0 134345267 r 0 134345279 r s 134345285 a 134345291 134345301 s 134345309"
  "a s s a r"
private theorem band78HighPart29_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart29 ⟨⟨35/128,77/256⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart30 : Tree := centroidTree%
  "0 0 134345237 r 0 134345251 r s 134345175 a 134345275 134345161 a s 134345277 134345145 a 134345263 134345131 a s s 134345043 134344911 a 134345029 134344895 a s 134345013 0 a"
  "134345029 s s a r"
private theorem band78HighPart30_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart30 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart28 : Tree := .split .a band78HighPart29 band78HighPart30
private theorem band78HighPart28_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart28 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart29_ok,band78HighPart30_ok⟩

private def band78HighPart20 : Tree := .split .s band78HighPart21 band78HighPart28
private theorem band78HighPart20_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart20 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart21_ok,band78HighPart28_ok⟩

private def band78HighPart18 : Tree := .split .r band78HighPart19 band78HighPart20
private theorem band78HighPart18_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart18 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart19_ok,band78HighPart20_ok⟩

private def band78HighPart16 : Tree := .split .a band78HighPart17 band78HighPart18
private theorem band78HighPart16_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart16 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart17_ok,band78HighPart18_ok⟩

private def band78HighPart32 : Tree := centroidTree%
  "2 2 0 2 783041 a r s s 0 2 1176255 0 913815 1176041 a r s 0 913831 1176057 a r 0 913847 1176073 a r s s s 0"
  "2 2 1700365 a s 1438191 135918111 a 1438209 135918131 a s s 1438227 135918149 a 1438245 135918169 a s 135655989 135918187 a 135656007 135918205 a s s s r a r"
  "a"
private theorem band78HighPart32_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart32 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart34 : Tree := centroidTree%
  "0"
private theorem band78HighPart34_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart34 ⟨⟨35/128,21/64⟩,⟨0,1/8⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart36 : Tree := centroidTree%
  "0 6 134345321 r 134345331 s 134345323 a 134345351 134345345 a s r 0 134345325 134345333 a r 0 134345347 134345357 a r s a 0 134345373 134345367 a r 0 134345393"
  "134345389 a r s 0 134345371 134345351 a r 0 134345393 134345337 a r s a s 0 134345249 134345115 a r 0 134345233 0 a r s 134345249 0 s s"
  "0 a a"
private theorem band78HighPart36_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart36 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart37 : Tree := centroidTree%
  "0 134345413 134345411 a r 0 134345435 134345433 a r s 0 134345455 0 a r 0 s s 0 134345415 0 a r 0 s 0 s a 0 a"
private theorem band78HighPart37_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart37 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart35 : Tree := .split .s band78HighPart36 band78HighPart37
private theorem band78HighPart35_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart35 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart36_ok,band78HighPart37_ok⟩

private def band78HighPart33 : Tree := .split .r band78HighPart34 band78HighPart35
private theorem band78HighPart33_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart33 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart34_ok,band78HighPart35_ok⟩

private def band78HighPart31 : Tree := .split .a band78HighPart32 band78HighPart33
private theorem band78HighPart31_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart31 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart32_ok,band78HighPart33_ok⟩

private def band78HighPart15 : Tree := .split .s band78HighPart16 band78HighPart31
private theorem band78HighPart15_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart15 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart16_ok,band78HighPart31_ok⟩

private def band78HighPart13 : Tree := .split .s band78HighPart14 band78HighPart15
private theorem band78HighPart13_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart13 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart14_ok,band78HighPart15_ok⟩

private def band78HighPart42 : Tree := centroidTree%
  "125669"
private theorem band78HighPart42_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart42 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart44 : Tree := centroidTree%
  "0"
private theorem band78HighPart44_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart44 ⟨⟨21/64,49/128⟩,⟨0,1/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart46 : Tree := centroidTree%
  "2 2 0 6 6 0 134344095 r 0 134344195 r s a s r a s"
private theorem band78HighPart46_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart46 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart48 : Tree := centroidTree%
  "0"
private theorem band78HighPart48_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart48 ⟨⟨91/256,49/128⟩,⟨1/8,3/16⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart50 : Tree := centroidTree%
  "125869 126069 125969 0 134343797 r s a s 0 134343897 r 0 134343997 r s 0 134343897 r 0 134343997 r s a 0 134344095 r 0 134344195 r s 0"
  "134344095 r 0 134344195 r s a s s"
private theorem band78HighPart50_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart50 ⟨⟨91/256,189/512⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart51 : Tree := centroidTree%
  "125869 125769 0 134343597 r s a 0 134343697 r 0 134343797 r s 0 134343697 r 0 134343797 r s a s 0 134343897 r 0 134343997 r s 0 134343897"
  "r 0 134343997 r s a 0 134344095 r 0 134344195 r s 134344069 134344059 s a s s"
private theorem band78HighPart51_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart51 ⟨⟨189/512,49/128⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart49 : Tree := .split .a band78HighPart50 band78HighPart51
private theorem band78HighPart49_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart49 ⟨⟨91/256,49/128⟩,⟨3/16,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart50_ok,band78HighPart51_ok⟩

private def band78HighPart47 : Tree := .split .r band78HighPart48 band78HighPart49
private theorem band78HighPart47_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart47 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart48_ok,band78HighPart49_ok⟩

private def band78HighPart45 : Tree := .split .a band78HighPart46 band78HighPart47
private theorem band78HighPart45_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart45 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart46_ok,band78HighPart47_ok⟩

private def band78HighPart43 : Tree := .split .r band78HighPart44 band78HighPart45
private theorem band78HighPart43_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart43 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart44_ok,band78HighPart45_ok⟩

private def band78HighPart41 : Tree := .split .s band78HighPart42 band78HighPart43
private theorem band78HighPart41_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart41 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart42_ok,band78HighPart43_ok⟩

private def band78HighPart52 : Tree := centroidTree%
  "0 0 0 134343397 134343797 134343991 s s 125267 134343397 s 0 s a r r r 0 0 0 a r 0 s 0 s a"
private theorem band78HighPart52_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart52 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart40 : Tree := .split .a band78HighPart41 band78HighPart52
private theorem band78HighPart40_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart40 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart41_ok,band78HighPart52_ok⟩

private def band78HighPart55 : Tree := centroidTree%
  "0"
private theorem band78HighPart55_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart55 ⟨⟨21/64,49/128⟩,⟨0,1/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart59 : Tree := centroidTree%
  "0"
private theorem band78HighPart59_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart59 ⟨⟨21/64,91/256⟩,⟨1/8,3/16⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart61 : Tree := centroidTree%
  "6 2 0 134344689 r 0 134344787 r s a 6 0 134344917 r s 0 134344795 r 0 134344787 r s a s s"
private theorem band78HighPart61_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart61 ⟨⟨21/64,175/512⟩,⟨3/16,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart62 : Tree := centroidTree%
  "6 0 134344393 r s 0 134344295 r 0 134344393 r s a 0 134344491 r 0 134344591 r s 0 134344491 r 0 134344557 r s a s 0 134344681 r"
  "0 134344671 r s 0 134344549 r 0 134344539 r s a 0 134344663 r 0 134344655 r s 0 134344531 r 0 134344521 r s a s s"
private theorem band78HighPart62_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart62 ⟨⟨175/512,91/256⟩,⟨3/16,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart60 : Tree := .split .a band78HighPart61 band78HighPart62
private theorem band78HighPart60_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart60 ⟨⟨21/64,91/256⟩,⟨3/16,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart61_ok,band78HighPart62_ok⟩

private def band78HighPart58 : Tree := .split .r band78HighPart59 band78HighPart60
private theorem band78HighPart58_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart58 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart59_ok,band78HighPart60_ok⟩

private def band78HighPart63 : Tree := centroidTree%
  "0 0 134344295 r 0 134344393 r s 0 134344295 r 0 134344309 r s a 0 134344433 r 0 134344425 r s 0 134344299 r 134344291 s a s 0 134344415"
  "r 0 134344405 r s 134344281 a 134344397 134344261 a s s 0 134344185 r 134344175 s 0 a 134344165 0 a s 0 0 a 0 s s a r"
private theorem band78HighPart63_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart63 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart57 : Tree := .split .a band78HighPart58 band78HighPart63
private theorem band78HighPart57_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart57 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart58_ok,band78HighPart63_ok⟩

private def band78HighPart65 : Tree := centroidTree%
  "0 0 134344909 r 0 134344901 r s 0 134344777 r 0 134344769 r s a 0 134344893 r 0 134344885 r s 0 134344761 r 0 134344753 r s a s"
  "0 134344875 r 0 134344867 r s 134344743 134344735 s a 0 134344859 r 134344851 s 134344727 a s s 0 134344645 r 0 134344637 r s 134344513 a 134344627 134344493 a"
  "s 134344611 134344475 a 134344593 134344457 a s s a r"
private theorem band78HighPart65_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart65 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart66 : Tree := centroidTree%
  "0 134344377 0 a r 0 134344359 0 a r s 0 0 0 a r 0 s s 0 a"
private theorem band78HighPart66_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart66 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart64 : Tree := .split .a band78HighPart65 band78HighPart66
private theorem band78HighPart64_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart64 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart65_ok,band78HighPart66_ok⟩

private def band78HighPart56 : Tree := .split .s band78HighPart57 band78HighPart64
private theorem band78HighPart56_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart56 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart57_ok,band78HighPart64_ok⟩

private def band78HighPart54 : Tree := .split .r band78HighPart55 band78HighPart56
private theorem band78HighPart54_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart54 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart55_ok,band78HighPart56_ok⟩

private def band78HighPart67 : Tree := centroidTree%
  "0 0 0 a r 0 s 0 s 0 a"
private theorem band78HighPart67_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart67 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart53 : Tree := .split .a band78HighPart54 band78HighPart67
private theorem band78HighPart53_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart53 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart54_ok,band78HighPart67_ok⟩

private def band78HighPart39 : Tree := .split .s band78HighPart40 band78HighPart53
private theorem band78HighPart39_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart39 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart40_ok,band78HighPart53_ok⟩

private def band78HighPart68 : Tree := centroidTree%
  "0 0 134344843 134344709 a 134344827 134344693 a s 134344809 134344675 a 134344793 0 a s s 134344777 0 a 0 s 0 s s 134344575 0 a 0 0 a s"
  "0 s 0 s a r r 0 a 0 a 0 0 a s"
private theorem band78HighPart68_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart68 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart38 : Tree := .split .s band78HighPart39 band78HighPart68
private theorem band78HighPart38_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart38 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart39_ok,band78HighPart68_ok⟩

private def band78HighPart12 : Tree := .split .a band78HighPart13 band78HighPart38
private theorem band78HighPart12_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart12 ⟨⟨7/32,7/16⟩,⟨0,1/4⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart13_ok,band78HighPart38_ok⟩

private def band78HighPart69 : Tree := centroidTree%
  "134344841 134344195 134344195 a 134344791 134344163 a s a 2 134344741 a 134344691 134344691 134344691 134344675 134344659 0 r s s a a s 134344741 134344003 a 134344691 134343841 a 134344675 134344187"
  "134344151 s a 134343611 134343015 a a s 121563 r s a s"
private theorem band78HighPart69_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart69 ⟨⟨7/32,7/16⟩,⟨1/4,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart11 : Tree := .split .r band78HighPart12 band78HighPart69
private theorem band78HighPart11_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart12_ok,band78HighPart69_ok⟩

private def band78HighPart9 : Tree := .split .a band78HighPart10 band78HighPart11
private theorem band78HighPart9_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart9 ⟨⟨0,7/16⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart10_ok,band78HighPart11_ok⟩

private def band78HighPart70 : Tree := centroidTree%
  "0 113737 0 134331355 a s a"
private theorem band78HighPart70_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart70 ⟨⟨0,7/16⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart8 : Tree := .split .r band78HighPart9 band78HighPart70
private theorem band78HighPart8_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart9_ok,band78HighPart70_ok⟩

private def band78HighPart6 : Tree := .split .s band78HighPart7 band78HighPart8
private theorem band78HighPart6_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart7_ok,band78HighPart8_ok⟩

private def band78HighPart73 : Tree := centroidTree%
  "121543 119823 121543 120689 0 134339271 r s a 113885 r s a 123223 122389 0 134340951 r s a 113829 r 124049 0 a 0 0 a s 134342591 r 0"
  "134341777 r 0 134342287 r s a 113793 r s 0 134340117 r 0 134340951 r s 0 134340117 r 0 134340311 r s a 0 134341297 r 0 134341159 r s"
  "0 134340151 r 0 134339991 r s a s 113829 r a s"
private theorem band78HighPart73_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart73 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart75 : Tree := centroidTree%
  "119823 118945 0 134337551 r s a 0 134338417 r 0 134339271 r s 0 134338417 r 0 134338377 r s a s 113939 r 0 134336673 r 0 134337551 r s"
  "0 134336673 r 0 134336527 r s a 0 134337439 r 0 134337211 r s 0 134336275 r 0 134336025 r s a s 113939 r a"
private theorem band78HighPart75_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart75 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart76 : Tree := centroidTree%
  "0 134339335 r 0 134339153 r s 0 134338171 r 0 134337967 r s a 0 134338971 r 0 134338789 r s 134337763 134337559 s a s 0 134336983 r 134336757 s"
  "118047 a 118801 117545 a s a 113829 r"
private theorem band78HighPart76_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart76 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart74 : Tree := .split .s band78HighPart75 band78HighPart76
private theorem band78HighPart74_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart74 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart75_ok,band78HighPart76_ok⟩

private def band78HighPart72 : Tree := .split .a band78HighPart73 band78HighPart74
private theorem band78HighPart72_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart72 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart73_ok,band78HighPart74_ok⟩

private def band78HighPart78 : Tree := centroidTree%
  "0 134343273 r 0 134343175 r s 0 134342169 r 0 134342051 r s a 113737 r 0 134343075 r 0 134342977 r s 0 134341933 r 0 134341813 r s a"
  "113681 r s 0 134341019 r 0 134340881 r s 0 134339831 r 134339671 s a 0 134340741 r 134340603 s 134339509 a s 113737 r a 134338607 119625 a 134338243 119217"
  "a s 118347 0 a 0 0 a s a 113737 r a"
private theorem band78HighPart78_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart78 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart80 : Tree := centroidTree%
  "0 134342877 r 0 134342779 r s 0 134341695 r 134341577 s a 134340463 134339189 a a 113627 r 134337879 0 a 113627 r 0 113627 r a a"
private theorem band78HighPart80_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart80 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart82 : Tree := centroidTree%
  "0 134342507 134341891 a r 0 134342405 134341779 a r s 134341459 0 134341139 134340487 a r s a 134340185 134338869 a a 0 0 a a"
private theorem band78HighPart82_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart82 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart83 : Tree := centroidTree%
  "134331299 134331299 a 86773 0 0 63559 0 s a 63559 63525 0 s 63525 63493 0 s 63493 0 s a s a s 63559 63525 63493 63493 0 r s"
  "63493 63493 0 r s a s 63525 63493 63493 0 r s 63493 63493 0 r s a s a s a a a r r"
private theorem band78HighPart83_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart83 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart81 : Tree := .split .r band78HighPart82 band78HighPart83
private theorem band78HighPart81_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart81 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart82_ok,band78HighPart83_ok⟩

private def band78HighPart79 : Tree := .split .s band78HighPart80 band78HighPart81
private theorem band78HighPart79_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart79 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart80_ok,band78HighPart81_ok⟩

private def band78HighPart77 : Tree := .split .s band78HighPart78 band78HighPart79
private theorem band78HighPart77_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart77 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart78_ok,band78HighPart79_ok⟩

private def band78HighPart71 : Tree := .split .s band78HighPart72 band78HighPart77
private theorem band78HighPart71_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart71 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart72_ok,band78HighPart77_ok⟩

private def band78HighPart5 : Tree := .split .a band78HighPart6 band78HighPart71
private theorem band78HighPart5_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart6_ok,band78HighPart71_ok⟩

private def band78HighPart3 : Tree := .split .s band78HighPart4 band78HighPart5
private theorem band78HighPart3_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart4_ok,band78HighPart5_ok⟩

private def band78HighPart86 : Tree := centroidTree%
  "110485 114381 116245 117157 0 134335785 r s 0 134334885 r 0 134334793 r s a s 67225109 67224183 67224333 s a 67225111 67224789 s 67223985 a s a 114051 r s"
  "67223245 67221325 67222233 67221169 a s a 67223591 67222495 a 113985 0 a s 67221389 0 a 0 s a s 134331871 r a s"
private theorem band78HighPart86_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart86 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart87 : Tree := centroidTree%
  "67219349 67215195 67217307 67218629 s 67217891 a s 134328213 r a 67221325 67220665 s 67219557 a 0 0 a s 134331435 r 67217507 67215441 a 106401 104127 a s a s"
private theorem band78HighPart87_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart87 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart85 : Tree := .split .a band78HighPart86 band78HighPart87
private theorem band78HighPart85_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart85 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart86_ok,band78HighPart87_ok⟩

private def band78HighPart89 : Tree := centroidTree%
  "0 134335643 r 0 134335369 r s 0 134334493 r 116467 s a 0 134335095 r 117093 s 116169 a s 115603 114427 a 114959 0 a s a 116819 115573 a"
  "0 0 a s 0 a s 113939 r 0 0 a 134331541 r 113095 s 112375 s 111449 a a 109047 106615 a 107211 104577 a s 67214329 103331 s a"
  "a"
private theorem band78HighPart89_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart89 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart91 : Tree := centroidTree%
  "0 0 a 0 s 0 a 0 a"
private theorem band78HighPart91_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart91 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart93 : Tree := centroidTree%
  "134331465"
private theorem band78HighPart93_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart93 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart96 : Tree := centroidTree%
  "134331355"
private theorem band78HighPart96_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart96 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart98 : Tree := centroidTree%
  "134331299"
private theorem band78HighPart98_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart98 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart100 : Tree := centroidTree%
  "134331281"
private theorem band78HighPart100_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart100 ⟨⟨7/8,21/16⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart102 : Tree := centroidTree%
  "86749"
private theorem band78HighPart102_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart102 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart105 : Tree := centroidTree%
  "86725"
private theorem band78HighPart105_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart105 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart107 : Tree := centroidTree%
  "63493 63493 4 r s 63493 63493 4 r s a 63493 63493 4 r s 63493 63493 4 r s a a 63493 63493 4 r s 63493 63493 4 r"
  "s a 63493 63493 4 r s 63493 63493 4 r s a a a"
private theorem band78HighPart107_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart107 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart108 : Tree := centroidTree%
  "63493 63493 4 r s 63493 63493 4 r s a 63493 0 4 r s 63493 0 4 r s a a 63493 0 4 r s 63493 0 4 r"
  "s a 63493 0 4 r s 63493 0 s a a a"
private theorem band78HighPart108_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart108 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart106 : Tree := .split .a band78HighPart107 band78HighPart108
private theorem band78HighPart106_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart106 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart107_ok,band78HighPart108_ok⟩

private def band78HighPart104 : Tree := .split .r band78HighPart105 band78HighPart106
private theorem band78HighPart104_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart104 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart105_ok,band78HighPart106_ok⟩

private def band78HighPart109 : Tree := centroidTree%
  "0 63493 0 s 0 a r 0 a 0 a 0 a"
private theorem band78HighPart109_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart109 ⟨⟨35/32,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart103 : Tree := .split .a band78HighPart104 band78HighPart109
private theorem band78HighPart103_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart103 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart104_ok,band78HighPart109_ok⟩

private def band78HighPart101 : Tree := .split .s band78HighPart102 band78HighPart103
private theorem band78HighPart101_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart101 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart102_ok,band78HighPart103_ok⟩

private def band78HighPart99 : Tree := .split .r band78HighPart100 band78HighPart101
private theorem band78HighPart99_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart99 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart100_ok,band78HighPart101_ok⟩

private def band78HighPart97 : Tree := .split .s band78HighPart98 band78HighPart99
private theorem band78HighPart97_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart97 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart98_ok,band78HighPart99_ok⟩

private def band78HighPart95 : Tree := .split .s band78HighPart96 band78HighPart97
private theorem band78HighPart95_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart95 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart96_ok,band78HighPart97_ok⟩

private def band78HighPart110 : Tree := centroidTree%
  "103541 0 s 0 a 0 a"
private theorem band78HighPart110_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart110 ⟨⟨21/16,7/4⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart94 : Tree := .split .a band78HighPart95 band78HighPart110
private theorem band78HighPart94_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart94 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart95_ok,band78HighPart110_ok⟩

private def band78HighPart92 : Tree := .split .s band78HighPart93 band78HighPart94
private theorem band78HighPart92_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart92 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart93_ok,band78HighPart94_ok⟩

private def band78HighPart90 : Tree := .split .r band78HighPart91 band78HighPart92
private theorem band78HighPart90_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart90 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart91_ok,band78HighPart92_ok⟩

private def band78HighPart88 : Tree := .split .s band78HighPart89 band78HighPart90
private theorem band78HighPart88_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart88 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart89_ok,band78HighPart90_ok⟩

private def band78HighPart84 : Tree := .split .s band78HighPart85 band78HighPart88
private theorem band78HighPart84_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart84 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart85_ok,band78HighPart88_ok⟩

private def band78HighPart2 : Tree := .split .a band78HighPart3 band78HighPart84
private theorem band78HighPart2_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart3_ok,band78HighPart84_ok⟩

private def band78HighPart0 : Tree := .split .s band78HighPart1 band78HighPart2
private theorem band78HighPart0_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart1_ok,band78HighPart2_ok⟩

private def band78HighPart112 : Tree := centroidTree%
  "67210737 67188041 67200619 67205909 67209399 67207883 a 67206367 67204845 a a s 67205909 67203323 67201797 a s 67203329 67203101 s 67203329 67201681 s a 67201353 s a a s s a"
private theorem band78HighPart112_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart112 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart113 : Tree := centroidTree%
  "67215195 67216015 67214127 a s 67215195 67213613 a 67212229 67210321 a s a 67213357 67211259 a 67211993 s 67210403 a s 67211909 67210199 a 67209591 s 67208483 67206761 a 67205789 s a"
  "67206219 67201995 a s a 67206177 67201957 s 67197735 s 67202749 84587 s a 67199301 67195841 a 67191921 s a a 0 0 a 134324719 0 0 a 0 a s r"
  "0 0 a a s"
private theorem band78HighPart113_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart113 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78HighPart111 : Tree := .split .s band78HighPart112 band78HighPart113
private theorem band78HighPart111_ok : accepts sharedFloor WideLog.register (1) band78High band78HighPart111 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart112_ok,band78HighPart113_ok⟩

def band78HighTree : Tree := .split .a band78HighPart0 band78HighPart111
private theorem band78HighTree_ok : accepts sharedFloor WideLog.register (1) band78High band78HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78HighPart0_ok,band78HighPart111_ok⟩

theorem band78High_checked : check sharedFloor WideLog.register (1) band78High band78HighTree band78Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band78HighTree_ok⟩

def band78Low : Band := ⟨77,88,21832/10000,43544/10000⟩

private def band78LowPart1 : Tree := centroidTree%
  "101873"
private theorem band78LowPart1_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart4 : Tree := centroidTree%
  "118057"
private theorem band78LowPart4_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart7 : Tree := centroidTree%
  "124863"
private theorem band78LowPart7_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart9 : Tree := centroidTree%
  "2"
private theorem band78LowPart9_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart13 : Tree := centroidTree%
  "2"
private theorem band78LowPart13_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart13 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart16 : Tree := centroidTree%
  "2"
private theorem band78LowPart16_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart16 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart18 : Tree := centroidTree%
  "2"
private theorem band78LowPart18_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart18 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart20 : Tree := centroidTree%
  "2"
private theorem band78LowPart20_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart20 ⟨⟨35/128,77/256⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart23 : Tree := centroidTree%
  "1"
private theorem band78LowPart23_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart23 ⟨⟨77/256,21/64⟩,⟨0,1/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart25 : Tree := centroidTree%
  "2"
private theorem band78LowPart25_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart25 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart27 : Tree := centroidTree%
  "6 1 2 6 6 1 6 134344897 a r s 6 6 134344897 a 6 134344897 a r s r 1 134344925 134344893 a r 134344929 s 134344925 134344893 a 134344925"
  "134344893 a r 134344929 s r s a a r s"
private theorem band78LowPart27_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart27 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart28 : Tree := centroidTree%
  "1 2 6 6 134345045 s 6 6 134345003 a 6 134345003 a r s r s a 1 6 134344951 a r 134344987 s 6 134344951 a 6 134344951 a r"
  "134344987 s r 134344983 s 134344925 a a r 1 6 134345041 a 6 134345041 a r r 1 134345097 134345033 a 134345097 134345033 a r r s 1 134344975 1 a"
  "134344975 134344909 a r 1 134344967 134344901 a r s r a s"
private theorem band78LowPart28_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart28 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart26 : Tree := .split .s band78LowPart27 band78LowPart28
private theorem band78LowPart26_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart26 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart27_ok,band78LowPart28_ok⟩

private def band78LowPart24 : Tree := .split .a band78LowPart25 band78LowPart26
private theorem band78LowPart24_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart24 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart25_ok,band78LowPart26_ok⟩

private def band78LowPart22 : Tree := .split .r band78LowPart23 band78LowPart24
private theorem band78LowPart22_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart22 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart23_ok,band78LowPart24_ok⟩

private def band78LowPart32 : Tree := centroidTree%
  "2"
private theorem band78LowPart32_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart32 ⟨⟨77/256,161/512⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart34 : Tree := centroidTree%
  "6"
private theorem band78LowPart34_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart34 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart35 : Tree := centroidTree%
  "2 6 6 6 134344897 a 6 134344897 a r s 6 6 134344897 a 6 134344897 a r s r 134344925 134344893 a 134344925 134344893 a r 134344929 s 134344925 134344893"
  "a 134344925 134344893 a r 134344929 s r s 6 6 134344897 a 6 134344897 a r s 6 6 134344897 a 134344937 r s r 134344925 134344893 a 134344925 134344893 a"
  "r 134344929 s 134344925 134344893 a 134344933 r 134344929 s r s r a a"
private theorem band78LowPart35_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart35 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart33 : Tree := .split .s band78LowPart34 band78LowPart35
private theorem band78LowPart33_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart33 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart34_ok,band78LowPart35_ok⟩

private def band78LowPart31 : Tree := .split .a band78LowPart32 band78LowPart33
private theorem band78LowPart31_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart31 ⟨⟨77/256,21/64⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart32_ok,band78LowPart33_ok⟩

private def band78LowPart37 : Tree := centroidTree%
  "2"
private theorem band78LowPart37_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart37 ⟨⟨77/256,161/512⟩,⟨1/4,3/8⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart40 : Tree := centroidTree%
  "2 6 6 6 134345003 a 6 134345003 a r s 6 6 134345003 a 6 134345003 a r s r s 6 6 6 134345003 a 6 134345003 a r s"
  "6 6 134345003 a 134345045 r s r s r a"
private theorem band78LowPart40_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart40 ⟨⟨161/512,329/1024⟩,⟨1/4,3/8⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart41 : Tree := centroidTree%
  "6 134344951 a 6 134344951 a r 134344987 s 6 134344951 a 6 134344951 a r 134344987 s r 134344983 s 6 134344951 a 6 134344951 a r 134344987 s 6 134344951"
  "a 134344991 r 134344987 s r 134344983 s r 134344925 a"
private theorem band78LowPart41_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart41 ⟨⟨329/1024,21/64⟩,⟨1/4,3/8⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart39 : Tree := .split .a band78LowPart40 band78LowPart41
private theorem band78LowPart39_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart39 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart40_ok,band78LowPart41_ok⟩

private def band78LowPart42 : Tree := centroidTree%
  "6 134345041 a 6 134345041 a r 6 134345041 a 6 134345041 a r r 134345097 134345033 a 134345097 134345033 a r 134345097 134345033 a 134345113 r r s 134344975 134344909 a"
  "134344975 134344909 a r 134344967 134344901 a 134344967 134344901 a r s 134344975 134344909 a 134344975 134344909 a r 134344967 134344901 a 134344983 r s r a"
private theorem band78LowPart42_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart42 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart38 : Tree := .split .s band78LowPart39 band78LowPart42
private theorem band78LowPart38_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart38 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart39_ok,band78LowPart42_ok⟩

private def band78LowPart36 : Tree := .split .a band78LowPart37 band78LowPart38
private theorem band78LowPart36_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart36 ⟨⟨77/256,21/64⟩,⟨1/4,3/8⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart37_ok,band78LowPart38_ok⟩

private def band78LowPart30 : Tree := .split .s band78LowPart31 band78LowPart36
private theorem band78LowPart30_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart30 ⟨⟨77/256,21/64⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart31_ok,band78LowPart36_ok⟩

private def band78LowPart43 : Tree := centroidTree%
  "134345503"
private theorem band78LowPart43_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart43 ⟨⟨77/256,21/64⟩,⟨3/8,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart29 : Tree := .split .r band78LowPart30 band78LowPart43
private theorem band78LowPart29_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart29 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart30_ok,band78LowPart43_ok⟩

private def band78LowPart21 : Tree := .split .r band78LowPart22 band78LowPart29
private theorem band78LowPart21_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart21 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart22_ok,band78LowPart29_ok⟩

private def band78LowPart19 : Tree := .split .a band78LowPart20 band78LowPart21
private theorem band78LowPart19_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart19 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart20_ok,band78LowPart21_ok⟩

private def band78LowPart17 : Tree := .split .s band78LowPart18 band78LowPart19
private theorem band78LowPart17_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart17 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart18_ok,band78LowPart19_ok⟩

private def band78LowPart15 : Tree := .split .a band78LowPart16 band78LowPart17
private theorem band78LowPart15_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart15 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart16_ok,band78LowPart17_ok⟩

private def band78LowPart44 : Tree := centroidTree%
  "121631"
private theorem band78LowPart44_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart44 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart14 : Tree := .split .r band78LowPart15 band78LowPart44
private theorem band78LowPart14_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart14 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart15_ok,band78LowPart44_ok⟩

private def band78LowPart12 : Tree := .split .s band78LowPart13 band78LowPart14
private theorem band78LowPart12_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart13_ok,band78LowPart14_ok⟩

private def band78LowPart49 : Tree := centroidTree%
  "125669"
private theorem band78LowPart49_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart49 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart52 : Tree := centroidTree%
  "1"
private theorem band78LowPart52_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart52 ⟨⟨21/64,49/128⟩,⟨0,1/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart54 : Tree := centroidTree%
  "2 2 6 1 6 6 6 1 134344095 134344095 a 134344095 134344095 a r r s a 6 1 6 1 a r 6 134344195 a 6 134344195 a r r"
  "s 1 134344145 134344145 a 134344145 134344145 a r 134344195 134344195 a 134344195 134344195 a r s r a s a r s a s"
private theorem band78LowPart54_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart54 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart56 : Tree := centroidTree%
  "125869 1 126069 125969 126069 1 126019 134343797 134343797 a 134343797 134343797 a r s r a s a r s 1 125869 125769 1 134343597 134343597 a r s a 1"
  "125919 134343697 s r 134343797 s 134343697 134343797 s a 1 134343697 134343697 a r 1 134343797 134343797 a r s a s r a"
private theorem band78LowPart56_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart56 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart60 : Tree := centroidTree%
  "1"
private theorem band78LowPart60_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart60 ⟨⟨91/256,189/512⟩,⟨1/8,3/16⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart62 : Tree := centroidTree%
  "126169 1 126119 126169 134343897 a 126169 134343897 a r s r a 1 6 134343947 a 6 134343947 a r r 1 134343997 134343997 a 134343997 134343997 a r r s"
  "1 134343947 134343947 a 134343947 134343947 a r 134343997 134343997 a 134343997 134343997 a r s r a s"
private theorem band78LowPart62_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart62 ⟨⟨91/256,371/1024⟩,⟨3/16,1/4⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart63 : Tree := centroidTree%
  "1 134343847 134343847 a 134343847 134343847 a r 134343897 134343897 a 134343897 134343897 a r s r 1 134343947 134343947 a 134343947 134343947 a r 134343997 s r s 134343897 134343997 s"
  "a"
private theorem band78LowPart63_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart63 ⟨⟨371/1024,189/512⟩,⟨3/16,1/4⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart61 : Tree := .split .a band78LowPart62 band78LowPart63
private theorem band78LowPart61_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart61 ⟨⟨91/256,189/512⟩,⟨3/16,1/4⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart62_ok,band78LowPart63_ok⟩

private def band78LowPart59 : Tree := .split .r band78LowPart60 band78LowPart61
private theorem band78LowPart59_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart59 ⟨⟨91/256,189/512⟩,⟨1/8,1/4⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart60_ok,band78LowPart61_ok⟩

private def band78LowPart64 : Tree := centroidTree%
  "1 1 134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s r 1 134344145 134344145 a 134344145 134344145 a r 134344195 s r s 1 134344047"
  "134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s r 134344195 s a 1 134344095 134344095 a r 1 134344195 134344195 a r s a r"
private theorem band78LowPart64_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart64 ⟨⟨91/256,189/512⟩,⟨1/8,1/4⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart58 : Tree := .split .s band78LowPart59 band78LowPart64
private theorem band78LowPart58_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart58 ⟨⟨91/256,189/512⟩,⟨1/8,1/4⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart59_ok,band78LowPart64_ok⟩

private def band78LowPart65 : Tree := centroidTree%
  "1 1 134343897 134343897 a r 1 134343997 134343997 a r s 1 134344095 134344095 a r 1 134344177 134344109 a r s s 1 134343897 134343897 a r 1 134343997 134343993"
  "a r s 134344069 134344059 s s a r"
private theorem band78LowPart65_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart65 ⟨⟨189/512,49/128⟩,⟨1/8,1/4⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart57 : Tree := .split .a band78LowPart58 band78LowPart65
private theorem band78LowPart57_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart57 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart58_ok,band78LowPart65_ok⟩

private def band78LowPart55 : Tree := .split .s band78LowPart56 band78LowPart57
private theorem band78LowPart55_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart55 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart56_ok,band78LowPart57_ok⟩

private def band78LowPart53 : Tree := .split .a band78LowPart54 band78LowPart55
private theorem band78LowPart53_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart53 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart54_ok,band78LowPart55_ok⟩

private def band78LowPart51 : Tree := .split .r band78LowPart52 band78LowPart53
private theorem band78LowPart51_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart51 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart52_ok,band78LowPart53_ok⟩

private def band78LowPart68 : Tree := centroidTree%
  "2"
private theorem band78LowPart68_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart68 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart70 : Tree := centroidTree%
  "2"
private theorem band78LowPart70_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart70 ⟨⟨21/64,175/512⟩,⟨1/4,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart72 : Tree := centroidTree%
  "6"
private theorem band78LowPart72_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart72 ⟨⟨175/512,91/256⟩,⟨1/4,1/2⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart75 : Tree := centroidTree%
  "6 6 6 134344095 134344095 a 134344095 134344095 a r 134344095 134344095 a 134344095 134344095 a r r s a 6 6 134344195 a 6 134344195 a r 6 134344195 a 6"
  "134344195 a r r s 134344145 134344145 a 134344145 134344145 a r 134344195 134344195 a 134344195 134344195 a r s 134344145 134344145 a 134344145 134344145 a r 134344195 134344195 a 134344195 134344195"
  "a r s r a s a"
private theorem band78LowPart75_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart75 ⟨⟨175/512,91/256⟩,⟨1/4,5/16⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart76 : Tree := centroidTree%
  "6 6 6 134344095 134344095 a 134344095 134344095 a r 134344095 134344095 a 134344095 134344095 a r r s a 6 6 134344195 a 6 134344195 a r 6 134344195 a 6"
  "134344195 a r r s 134344145 134344145 a 134344145 134344145 a r 134344195 134344195 a 134344195 134344195 a r s 134344145 134344145 a 134344145 134344145 a r 134344195 134344195 a 134344195 134344195"
  "a r s r a s a"
private theorem band78LowPart76_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart76 ⟨⟨175/512,91/256⟩,⟨5/16,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart74 : Tree := .split .r band78LowPart75 band78LowPart76
private theorem band78LowPart74_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart74 ⟨⟨175/512,91/256⟩,⟨1/4,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart75_ok,band78LowPart76_ok⟩

private def band78LowPart77 : Tree := centroidTree%
  "6 6 6 134344095 134344095 a 134344095 134344095 a r s a 134344095 r 6 6 134344195 a 6 134344195 a r 134344195 r s 134344145 134344145 a 134344145 134344145 a r"
  "134344195 134344195 a 134344195 134344195 a r s 134344195 r a s a 126019 r"
private theorem band78LowPart77_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart77 ⟨⟨175/512,91/256⟩,⟨3/8,1/2⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart73 : Tree := .split .r band78LowPart74 band78LowPart77
private theorem band78LowPart73_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart73 ⟨⟨175/512,91/256⟩,⟨1/4,1/2⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart74_ok,band78LowPart77_ok⟩

private def band78LowPart71 : Tree := .split .s band78LowPart72 band78LowPart73
private theorem band78LowPart71_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart71 ⟨⟨175/512,91/256⟩,⟨1/4,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart72_ok,band78LowPart73_ok⟩

private def band78LowPart69 : Tree := .split .a band78LowPart70 band78LowPart71
private theorem band78LowPart69_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart69 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart70_ok,band78LowPart71_ok⟩

private def band78LowPart67 : Tree := .split .s band78LowPart68 band78LowPart69
private theorem band78LowPart67_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart67 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart68_ok,band78LowPart69_ok⟩

private def band78LowPart81 : Tree := centroidTree%
  "125869 126069 125969 126069 126019 134343797 134343797 a 134343797 134343797 a r s 126019 134343797 134343797 a 134343797 134343797 a r s r 126019 134343797 134343797 a 134343797 134343797 a r s"
  "126019 134343797 134343797 a 134343797 134343797 a r s r r a s a s"
private theorem band78LowPart81_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart81 ⟨⟨91/256,189/512⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart82 : Tree := centroidTree%
  "125869 125769 134343597 134343597 a 134343597 134343597 a r 134343597 134343597 a 134343597 134343597 a r r s a 125919 134343697 s 125919 134343697 s r 134343797 s 125919 134343697 s 125919"
  "134343697 s r 134343797 s r 134343697 134343797 s 134343697 134343797 s r a 134343697 134343697 a 134343697 134343697 a r 134343797 134343797 a 134343797 134343797 a r s 134343697 134343697 a"
  "134343697 134343697 a r 134343797 134343797 a 134343797 134343797 a r s r a s"
private theorem band78LowPart82_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart82 ⟨⟨189/512,49/128⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart80 : Tree := .split .a band78LowPart81 band78LowPart82
private theorem band78LowPart80_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart80 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart81_ok,band78LowPart82_ok⟩

private def band78LowPart88 : Tree := centroidTree%
  "126169 126119 126169 134343897 a 126169 134343897 a r s 126119 126169 134343897 a 126169 134343897 a r s r a"
private theorem band78LowPart88_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart88 ⟨⟨91/256,371/1024⟩,⟨1/4,5/16⟩,⟨115/128,461/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart89 : Tree := centroidTree%
  "6 134343947 a 6 134343947 a r 6 134343947 a 6 134343947 a r r 134343997 134343997 a 134343997 134343997 a r 134343997 134343997 a 134343997 134343997 a r r s 134343947"
  "134343947 a 134343947 134343947 a r 134343997 134343997 a 134343997 134343997 a r s 134343947 134343947 a 134343947 134343947 a r 134343997 134343997 a 134343997 134343997 a r s r a"
private theorem band78LowPart89_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart89 ⟨⟨91/256,371/1024⟩,⟨1/4,5/16⟩,⟨461/512,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart87 : Tree := .split .s band78LowPart88 band78LowPart89
private theorem band78LowPart87_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart87 ⟨⟨91/256,371/1024⟩,⟨1/4,5/16⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart88_ok,band78LowPart89_ok⟩

private def band78LowPart90 : Tree := centroidTree%
  "134343847 134343847 a 134343847 134343847 a r 134343897 134343897 a 134343897 134343897 a r s 134343847 134343847 a 134343847 134343847 a r 134343897 134343897 a 134343897 134343897 a r s r 134343947"
  "134343947 a 134343947 134343947 a r 134343997 s 134343947 134343947 a 134343947 134343947 a r 134343997 s r s 134343897 134343997 s a"
private theorem band78LowPart90_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart90 ⟨⟨371/1024,189/512⟩,⟨1/4,5/16⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart86 : Tree := .split .a band78LowPart87 band78LowPart90
private theorem band78LowPart86_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart86 ⟨⟨91/256,189/512⟩,⟨1/4,5/16⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart87_ok,band78LowPart90_ok⟩

private def band78LowPart93 : Tree := centroidTree%
  "126169 126119 126169 134343897 a 126169 134343897 a r s 126119 126169 134343897 a 126169 134343897 a r s r a"
private theorem band78LowPart93_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart93 ⟨⟨91/256,371/1024⟩,⟨5/16,3/8⟩,⟨115/128,461/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart94 : Tree := centroidTree%
  "6 134343947 a 6 134343947 a r 6 134343947 a 6 134343947 a r r 134343997 134343997 a 134343997 134343997 a r 134343997 134343997 a 134343997 134343997 a r r s 134343947"
  "134343947 a 134343947 134343947 a r 134343997 134343997 a 134343997 134343997 a r s 134343947 134343947 a 134343947 134343947 a r 134343997 134343997 a 134343997 134343997 a r s r a"
private theorem band78LowPart94_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart94 ⟨⟨91/256,371/1024⟩,⟨5/16,3/8⟩,⟨461/512,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart92 : Tree := .split .s band78LowPart93 band78LowPart94
private theorem band78LowPart92_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart92 ⟨⟨91/256,371/1024⟩,⟨5/16,3/8⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart93_ok,band78LowPart94_ok⟩

private def band78LowPart95 : Tree := centroidTree%
  "134343847 134343847 a 134343847 134343847 a r 134343897 134343897 a 134343897 134343897 a r s 134343847 134343847 a 134343847 134343847 a r 134343897 134343897 a 134343897 134343897 a r s r 134343947"
  "134343947 a 134343947 134343947 a r 134343997 s 134343947 134343947 a 134343947 134343947 a r 134343997 s r s 134343897 134343997 s a"
private theorem band78LowPart95_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart95 ⟨⟨371/1024,189/512⟩,⟨5/16,3/8⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart91 : Tree := .split .a band78LowPart92 band78LowPart95
private theorem band78LowPart91_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart91 ⟨⟨91/256,189/512⟩,⟨5/16,3/8⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart92_ok,band78LowPart95_ok⟩

private def band78LowPart85 : Tree := .split .r band78LowPart86 band78LowPart91
private theorem band78LowPart85_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart85 ⟨⟨91/256,189/512⟩,⟨1/4,3/8⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart86_ok,band78LowPart91_ok⟩

private def band78LowPart99 : Tree := centroidTree%
  "134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s 134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s r 134344145"
  "134344145 a 134344145 134344145 a r 134344195 s 134344145 134344145 a 134344145 134344145 a r 134344195 s r s"
private theorem band78LowPart99_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart99 ⟨⟨91/256,735/2048⟩,⟨1/4,5/16⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart100 : Tree := centroidTree%
  "134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s 134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s r 134344145"
  "134344145 a 134344145 134344145 a r 134344195 s 134344145 134344145 a 134344145 134344145 a r 134344195 134344195 134344195 a r s r s"
private theorem band78LowPart100_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart100 ⟨⟨91/256,735/2048⟩,⟨5/16,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart98 : Tree := .split .r band78LowPart99 band78LowPart100
private theorem band78LowPart98_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart98 ⟨⟨91/256,735/2048⟩,⟨1/4,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart99_ok,band78LowPart100_ok⟩

private def band78LowPart101 : Tree := centroidTree%
  "134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s 134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s r 134344195"
  "s 134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s 134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s r"
  "134344195 s r"
private theorem band78LowPart101_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart101 ⟨⟨735/2048,371/1024⟩,⟨1/4,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart97 : Tree := .split .a band78LowPart98 band78LowPart101
private theorem band78LowPart97_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart97 ⟨⟨91/256,371/1024⟩,⟨1/4,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart98_ok,band78LowPart101_ok⟩

private def band78LowPart102 : Tree := centroidTree%
  "134344095 134344095 a 134344095 134344095 a r 134344095 134344095 a 134344095 134344095 a r r 134344195 134344195 a 134344195 134344195 a r 134344195 134344195 a 134344195 134344195 a r r s"
private theorem band78LowPart102_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart102 ⟨⟨371/1024,189/512⟩,⟨1/4,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart96 : Tree := .split .a band78LowPart97 band78LowPart102
private theorem band78LowPart96_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart96 ⟨⟨91/256,189/512⟩,⟨1/4,3/8⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart97_ok,band78LowPart102_ok⟩

private def band78LowPart84 : Tree := .split .s band78LowPart85 band78LowPart96
private theorem band78LowPart84_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart84 ⟨⟨91/256,189/512⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart85_ok,band78LowPart96_ok⟩

private def band78LowPart104 : Tree := centroidTree%
  "134343897 134343897 a 134343897 134343897 a r 134343997 134343997 a 134343997 134343997 a r s 134343897 134343897 a 134343897 134343897 a r 134343997 134343997 a 134343997 134343997 a r s r 134344095"
  "134344095 a 134344095 134344095 a r 134344177 134344109 a 134344177 134344109 a r s 134344095 134344095 a 134344095 134344095 a r 134344177 134344109 a 134344177 134344109 a r s r s"
private theorem band78LowPart104_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart104 ⟨⟨189/512,385/1024⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart105 : Tree := centroidTree%
  "134343897 134343897 a 134343897 134343897 a r 134343997 134343993 a 134343997 134343993 a r s 134343897 134343897 a 134343897 134343897 a r 134343997 134343993 a 134343997 134343993 a r s r 134344069"
  "134344059 s 134344069 134344059 s r s"
private theorem band78LowPart105_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart105 ⟨⟨385/1024,49/128⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart103 : Tree := .split .a band78LowPart104 band78LowPart105
private theorem band78LowPart103_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart103 ⟨⟨189/512,49/128⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart104_ok,band78LowPart105_ok⟩

private def band78LowPart83 : Tree := .split .a band78LowPart84 band78LowPart103
private theorem band78LowPart83_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart83 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart84_ok,band78LowPart103_ok⟩

private def band78LowPart79 : Tree := .split .s band78LowPart80 band78LowPart83
private theorem band78LowPart79_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart79 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart80_ok,band78LowPart83_ok⟩

private def band78LowPart107 : Tree := centroidTree%
  "125869 126069 125969 126069 126019 134343797 134343797 a 134343797 134343797 a r s 134343797 r a s a 134343797 r s 125869 125769 134343597 134343597 a 134343597 134343597 a r s a"
  "134343597 r 125919 134343697 s 125919 134343697 s r 134343797 s 134343797 r 134343697 134343797 s 134343797 r a 134343697 134343697 a 134343697 134343697 a r 134343797 134343797 a 134343797 134343797 a"
  "r s 134343797 r a s a"
private theorem band78LowPart107_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart107 ⟨⟨91/256,49/128⟩,⟨3/8,1/2⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart112 : Tree := centroidTree%
  "126169 126119 126169 134343897 a 126169 134343897 a r s a 134343897 r 6 134343947 a 6 134343947 a r 134343947 r 134343997 134343997 a 134343997 134343997 a r 134343997 r s"
  "134343947 134343947 a 134343947 134343947 a r 134343997 134343997 a 134343997 134343997 a r s 134343997 r a s"
private theorem band78LowPart112_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart112 ⟨⟨91/256,371/1024⟩,⟨3/8,7/16⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart113 : Tree := centroidTree%
  "134343847 134343847 a 134343847 134343847 a r 134343897 134343897 a 134343897 134343897 a r s 134343897 r 134343947 134343947 a 134343947 134343947 a r 134343997 s 134343997 r s 134343897 134343997 s"
  "a"
private theorem band78LowPart113_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart113 ⟨⟨371/1024,189/512⟩,⟨3/8,7/16⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart111 : Tree := .split .a band78LowPart112 band78LowPart113
private theorem band78LowPart111_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart111 ⟨⟨91/256,189/512⟩,⟨3/8,7/16⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart112_ok,band78LowPart113_ok⟩

private def band78LowPart114 : Tree := centroidTree%
  "134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s 134344095 r 134344145 134344145 a 134344145 134344145 a r 134344195 134344195 a 134344195 134344195 a r s"
  "134344195 r s 134344047 134344047 a 134344047 134344047 a r 134344095 134344095 a 134344095 134344095 a r s 134344095 r 134344195 s a 134344095 134344095 a 134344095 r 134344195 134344195 a 134344195"
  "r s a"
private theorem band78LowPart114_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart114 ⟨⟨91/256,189/512⟩,⟨3/8,7/16⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart110 : Tree := .split .s band78LowPart111 band78LowPart114
private theorem band78LowPart110_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart110 ⟨⟨91/256,189/512⟩,⟨3/8,7/16⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart111_ok,band78LowPart114_ok⟩

private def band78LowPart115 : Tree := centroidTree%
  "134344063"
private theorem band78LowPart115_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart115 ⟨⟨91/256,189/512⟩,⟨7/16,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart109 : Tree := .split .r band78LowPart110 band78LowPart115
private theorem band78LowPart109_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart109 ⟨⟨91/256,189/512⟩,⟨3/8,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart110_ok,band78LowPart115_ok⟩

private def band78LowPart116 : Tree := centroidTree%
  "134343897 134343897 a 134343897 r 134343997 134343997 a 134343997 r s 134343997 r 134344095 134344095 a 134344095 r 134344177 134344109 a 134344195 r s 134343747 r s 134343897 134343897 a 134343897 r"
  "134343997 134343993 a 134343997 r s 134343997 r 134344069 134344059 s 134343747 r s a"
private theorem band78LowPart116_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart116 ⟨⟨189/512,49/128⟩,⟨3/8,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart108 : Tree := .split .a band78LowPart109 band78LowPart116
private theorem band78LowPart108_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart108 ⟨⟨91/256,49/128⟩,⟨3/8,1/2⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart109_ok,band78LowPart116_ok⟩

private def band78LowPart106 : Tree := .split .s band78LowPart107 band78LowPart108
private theorem band78LowPart106_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart106 ⟨⟨91/256,49/128⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart107_ok,band78LowPart108_ok⟩

private def band78LowPart78 : Tree := .split .r band78LowPart79 band78LowPart106
private theorem band78LowPart78_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart78 ⟨⟨91/256,49/128⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart79_ok,band78LowPart106_ok⟩

private def band78LowPart66 : Tree := .split .a band78LowPart67 band78LowPart78
private theorem band78LowPart66_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart66 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart67_ok,band78LowPart78_ok⟩

private def band78LowPart50 : Tree := .split .r band78LowPart51 band78LowPart66
private theorem band78LowPart50_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart50 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart51_ok,band78LowPart66_ok⟩

private def band78LowPart48 : Tree := .split .s band78LowPart49 band78LowPart50
private theorem band78LowPart48_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart48 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart49_ok,band78LowPart50_ok⟩

private def band78LowPart119 : Tree := centroidTree%
  "1"
private theorem band78LowPart119_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart119 ⟨⟨49/128,7/16⟩,⟨0,1/8⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart121 : Tree := centroidTree%
  "125267 1 125469 125669 1 125569 134343297 a r 1 134343397 134343397 a r s a s 125369 1 125469 134343197 a r s 134343297 134343397 s s 134343197 134343397 s a"
  "a r s 1 1 125067 134342995 134342995 a s 134342795 1 a 134342995 1 a s a 134343197 134343197 a 134343397 1 a s 1 a s r r a"
private theorem band78LowPart121_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart121 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart122 : Tree := centroidTree%
  "1 1 134343497 134343497 a r 1 134343597 134343597 a r s 1 134343697 134343697 a r 134343797 s s 1 134343497 134343497 a r 134343597 s 134343797 s a 134343597 134343589"
  "a 134343703 134343565 a s a 134343955 134343819 a 134343933 134343797 a s 134343681 134343543 a 134343659 1 a s a s 134343451 1 a 1 s 1 s 1 a a"
  "r"
private theorem band78LowPart122_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart122 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart120 : Tree := .split .s band78LowPart121 band78LowPart122
private theorem band78LowPart120_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart120 ⟨⟨49/128,7/16⟩,⟨1/8,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart121_ok,band78LowPart122_ok⟩

private def band78LowPart118 : Tree := .split .r band78LowPart119 band78LowPart120
private theorem band78LowPart118_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart118 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart119_ok,band78LowPart120_ok⟩

private def band78LowPart126 : Tree := centroidTree%
  "125267"
private theorem band78LowPart126_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart126 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart128 : Tree := centroidTree%
  "125469 125669 125569 134343297 a 125569 134343297 a r 134343397 134343397 a 134343397 134343397 a r s 125569 134343297 a 125569 134343297 a r 134343397 134343397 a 134343397 134343397 a r s"
  "r a s 125369 125469 134343197 a 125469 134343197 a r s 125369 125469 134343197 a 125469 134343197 a r s r 134343297 134343397 s 134343297 134343397 s r s 134343197 134343397"
  "s a a"
private theorem band78LowPart128_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart128 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart129 : Tree := centroidTree%
  "125469 125669 125569 134343297 a 125569 134343297 a r 134343397 134343397 a 134343397 134343397 a r s 134343397 r a s 125369 125469 134343197 a 125469 134343197 a r s 134343197 r"
  "134343297 134343397 s 134343397 r s 134343197 134343397 s a a"
private theorem band78LowPart129_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart129 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart127 : Tree := .split .r band78LowPart128 band78LowPart129
private theorem band78LowPart127_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart127 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart128_ok,band78LowPart129_ok⟩

private def band78LowPart125 : Tree := .split .s band78LowPart126 band78LowPart127
private theorem band78LowPart125_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart125 ⟨⟨49/128,105/256⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart126_ok,band78LowPart127_ok⟩

private def band78LowPart131 : Tree := centroidTree%
  "125067 134342995 134342995 a 134342995 134342995 a r 134342995 134342995 a 134342995 r r s 134343197 134343197 a 134343197 134343197 a r 134343397 134343335 a 134343397 134343335 a r s 134343197 134343197"
  "a 134343197 r 134343397 134343335 a 134343397 r s r s"
private theorem band78LowPart131_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart131 ⟨⟨105/256,217/512⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart132 : Tree := centroidTree%
  "134342795 134342795 a 134342795 134342795 a r 134342995 134342995 a 134342995 134342995 a r s 134342795 134342795 a 134342795 134342795 a r 134342995 134342995 a 134342995 r s r 134343197 134343081 a"
  "134343197 134343081 a r 134343237 134343195 134343055 a r s 134343197 134343081 a 134343197 r 134343195 134343055 a 134343237 r s r s"
private theorem band78LowPart132_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart132 ⟨⟨217/512,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart130 : Tree := .split .a band78LowPart131 band78LowPart132
private theorem band78LowPart130_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart130 ⟨⟨105/256,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart131_ok,band78LowPart132_ok⟩

private def band78LowPart124 : Tree := .split .a band78LowPart125 band78LowPart130
private theorem band78LowPart124_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart124 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart125_ok,band78LowPart130_ok⟩

private def band78LowPart136 : Tree := centroidTree%
  "134343497 134343497 a 134343497 134343497 a r 134343597 134343597 a 134343597 134343597 a r s 134343497 134343497 a 134343497 134343497 a r 134343597 134343597 a 134343597 134343597 a r s r 134343697"
  "134343697 a 134343697 134343697 a r 134343797 s 134343697 134343697 a 134343697 134343697 a r 134343797 s r s 134343955 134343933 s s 134343497 134343497 a 134343497 134343497 a r 134343597 s"
  "134343497 134343497 a 134343497 134343497 a r 134343597 s r 134343797 s 134343819 s a"
private theorem band78LowPart136_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart136 ⟨⟨49/128,203/512⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart137 : Tree := centroidTree%
  "134343597 134343589 a 134343597 134343589 a r 134343703 134343565 a 134343703 134343565 a r s 134343681 134343543 a 134343681 134343543 a r 134343659 134343519 a 134343659 134343519 a r s s"
private theorem band78LowPart137_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart137 ⟨⟨203/512,105/256⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart135 : Tree := .split .a band78LowPart136 band78LowPart137
private theorem band78LowPart135_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart135 ⟨⟨49/128,105/256⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart136_ok,band78LowPart137_ok⟩

private def band78LowPart138 : Tree := centroidTree%
  "134343451 134343311 a 134343451 134343311 a r 134343427 134343287 a 134343427 134343287 a r s 134343443 s 134343213 134343163 s a"
private theorem band78LowPart138_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart138 ⟨⟨105/256,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart134 : Tree := .split .a band78LowPart135 band78LowPart138
private theorem band78LowPart134_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart134 ⟨⟨49/128,7/16⟩,⟨1/4,3/8⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart135_ok,band78LowPart138_ok⟩

private def band78LowPart140 : Tree := centroidTree%
  "134343497 134343497 a 134343497 134343497 a r 134343597 134343597 a 134343597 134343597 a r s 134343597 r 134343697 134343697 a 134343697 134343697 a r 134343797 s 134343797 r s 134343497 134343497 a"
  "134343497 134343497 a r 134343597 s 134343597 r 134343797 s a 134343597 134343589 a 134343597 r 134343703 134343565 a 134343741 r s a 134343955 134343819 a 134343991 r 134343933 134343797 a 134343747"
  "r s 134343681 134343543 a 134343719 r 134343659 134343519 a 134343697 r s a s"
private theorem band78LowPart140_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart140 ⟨⟨49/128,105/256⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart141 : Tree := centroidTree%
  "134343451 134343311 a 134343489 r 134343427 134343287 a 134343467 r s 134343443 s 134343213 134343163 s a"
private theorem band78LowPart141_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart141 ⟨⟨105/256,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart139 : Tree := .split .a band78LowPart140 band78LowPart141
private theorem band78LowPart139_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart139 ⟨⟨49/128,7/16⟩,⟨3/8,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart140_ok,band78LowPart141_ok⟩

private def band78LowPart133 : Tree := .split .r band78LowPart134 band78LowPart139
private theorem band78LowPart133_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart133 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart134_ok,band78LowPart139_ok⟩

private def band78LowPart123 : Tree := .split .s band78LowPart124 band78LowPart133
private theorem band78LowPart123_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart123 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart124_ok,band78LowPart133_ok⟩

private def band78LowPart117 : Tree := .split .r band78LowPart118 band78LowPart123
private theorem band78LowPart117_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart117 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart118_ok,band78LowPart123_ok⟩

private def band78LowPart47 : Tree := .split .a band78LowPart48 band78LowPart117
private theorem band78LowPart47_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart47 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart48_ok,band78LowPart117_ok⟩

private def band78LowPart142 : Tree := centroidTree%
  "124209"
private theorem band78LowPart142_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart142 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart46 : Tree := .split .r band78LowPart47 band78LowPart142
private theorem band78LowPart46_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart46 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart47_ok,band78LowPart142_ok⟩

private def band78LowPart147 : Tree := centroidTree%
  "1"
private theorem band78LowPart147_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart147 ⟨⟨21/64,49/128⟩,⟨0,1/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart152 : Tree := centroidTree%
  "6"
private theorem band78LowPart152_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart152 ⟨⟨21/64,175/512⟩,⟨1/8,1/4⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart155 : Tree := centroidTree%
  "1"
private theorem band78LowPart155_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart155 ⟨⟨175/512,91/256⟩,⟨1/8,3/16⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart157 : Tree := centroidTree%
  "6 6 6 1 6 1 a r s 6 6 134344393 a 6 134344393 a r s r a s"
private theorem band78LowPart157_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart157 ⟨⟨175/512,357/1024⟩,⟨3/16,1/4⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart158 : Tree := centroidTree%
  "1 6 1 a r 1 s 6 134344245 a 6 134344245 a r 134344295 134344295 a 134344295 134344295 a r s r 1 134344343 134344343 a 134344343 134344343 a r 134344393"
  "134344393 a 134344393 134344393 a r s r s 1 134344245 134344245 a 134344245 134344245 a r 134344295 134344295 a 134344295 134344295 a r s r 1 134344343 134344393 s r s"
  "a"
private theorem band78LowPart158_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart158 ⟨⟨357/1024,91/256⟩,⟨3/16,1/4⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart156 : Tree := .split .a band78LowPart157 band78LowPart158
private theorem band78LowPart156_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart156 ⟨⟨175/512,91/256⟩,⟨3/16,1/4⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart157_ok,band78LowPart158_ok⟩

private def band78LowPart154 : Tree := .split .r band78LowPart155 band78LowPart156
private theorem band78LowPart154_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart154 ⟨⟨175/512,91/256⟩,⟨1/8,1/4⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart155_ok,band78LowPart156_ok⟩

private def band78LowPart160 : Tree := centroidTree%
  "1"
private theorem band78LowPart160_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart160 ⟨⟨175/512,91/256⟩,⟨1/8,3/16⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart162 : Tree := centroidTree%
  "6 1 6 1 a r 1 1 1 a r s 6 134344541 a 6 134344541 a r 134344591 134344591 a 134344591 134344591 a r s r s 1 134344443 134344443"
  "a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s r 1 134344541 134344541 a 134344541 134344541 a r 134344591 134344561 a 134344591 134344561 a r s r s"
  "a"
private theorem band78LowPart162_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart162 ⟨⟨175/512,357/1024⟩,⟨3/16,1/4⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart163 : Tree := centroidTree%
  "1 134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s r 134344541 s 134344483 134344473 s a"
private theorem band78LowPart163_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart163 ⟨⟨357/1024,91/256⟩,⟨3/16,1/4⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart161 : Tree := .split .a band78LowPart162 band78LowPart163
private theorem band78LowPart161_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart161 ⟨⟨175/512,91/256⟩,⟨3/16,1/4⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart162_ok,band78LowPart163_ok⟩

private def band78LowPart159 : Tree := .split .r band78LowPart160 band78LowPart161
private theorem band78LowPart159_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart159 ⟨⟨175/512,91/256⟩,⟨1/8,1/4⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart160_ok,band78LowPart161_ok⟩

private def band78LowPart153 : Tree := .split .s band78LowPart154 band78LowPart159
private theorem band78LowPart153_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart153 ⟨⟨175/512,91/256⟩,⟨1/8,1/4⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart154_ok,band78LowPart159_ok⟩

private def band78LowPart151 : Tree := .split .a band78LowPart152 band78LowPart153
private theorem band78LowPart151_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart151 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart152_ok,band78LowPart153_ok⟩

private def band78LowPart166 : Tree := centroidTree%
  "1 2 6 6 1 6 1 a r s 6 6 134344685 a 6 134344685 a r s r 1 134344713 1 a r 1 s 134344713 134344679 a 134344713 134344679"
  "a r 134344709 134344675 a 134344709 134344675 a r s r s a a r"
private theorem band78LowPart166_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart166 ⟨⟨21/64,175/512⟩,⟨1/8,1/4⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart167 : Tree := centroidTree%
  "1 6 6 6 1 6 134344791 a r s 6 6 134344791 a 6 134344791 a r s r a s 1 6 134344737 a r 1 134344765 1 a r"
  "s 6 134344737 a 6 134344737 a r 134344765 134344733 a 134344765 134344733 a r s r 1 134344761 1 a r 1 s 134344761 134344729 a 134344761 134344729 a r 134344765"
  "s r s 1 134344713 134344709 s r 134344703 s a a r"
private theorem band78LowPart167_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart167 ⟨⟨21/64,175/512⟩,⟨1/8,1/4⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart165 : Tree := .split .s band78LowPart166 band78LowPart167
private theorem band78LowPart165_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart165 ⟨⟨21/64,175/512⟩,⟨1/8,1/4⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart166_ok,band78LowPart167_ok⟩

private def band78LowPart168 : Tree := centroidTree%
  "1 1 134344639 134344623 a 134344639 134344623 a r 134344651 134344619 a 134344651 134344619 a r s r 1 134344647 134344613 a 134344647 134344613 a r 134344651 s r s r 1"
  "134344597 134344589 s r a 1 1 134344531 134344465 a r 1 134344523 134344455 a r s r a 1 1 134344647 134344579 a r 1 134344637 134344571 a r s r"
  "1 1 134344513 134344447 a r 134344521 s r a s"
private theorem band78LowPart168_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart168 ⟨⟨175/512,91/256⟩,⟨1/8,1/4⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart164 : Tree := .split .a band78LowPart165 band78LowPart168
private theorem band78LowPart164_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart164 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart165_ok,band78LowPart168_ok⟩

private def band78LowPart150 : Tree := .split .s band78LowPart151 band78LowPart164
private theorem band78LowPart150_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart150 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart151_ok,band78LowPart164_ok⟩

private def band78LowPart169 : Tree := centroidTree%
  "1 134344295 134344393 s 134344417 s 134344369 134344349 s a 1 134344295 134344235 a r 1 134344291 134344225 a r s 1 134344281 134344215 a r 134344291 s s a 1 134344167"
  "134344099 a r 134344175 s 134344165 s 134344049 a a 1 134344397 134344331 a r 134344405 s 134344397 s 134344281 a 134344145 134344009 a 134344125 134343987 a s a s r"
private theorem band78LowPart169_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart169 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart149 : Tree := .split .a band78LowPart150 band78LowPart169
private theorem band78LowPart149_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart149 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart150_ok,band78LowPart169_ok⟩

private def band78LowPart174 : Tree := centroidTree%
  "1 6 1 6 134344843 a r 1 6 134344839 a r s 6 134344843 a 6 134344843 a r 6 134344839 a 6 134344839 a r s r s r 1"
  "1 134344819 1 a r 134344823 s 134344819 134344787 a 134344819 134344787 a r 134344823 s r 134344819 s r a 1 1 134344761 134344695 a r 1 134344753 134344687 a r"
  "s r a"
private theorem band78LowPart174_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart174 ⟨⟨21/64,175/512⟩,⟨1/8,1/4⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart175 : Tree := centroidTree%
  "1 134344877 134344877 134344873 s r 134344867 s r 134344811 a 1 1 134344745 134344677 a r 1 134344735 134344669 a r s r a"
private theorem band78LowPart175_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart175 ⟨⟨21/64,175/512⟩,⟨1/8,1/4⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart173 : Tree := .split .s band78LowPart174 band78LowPart175
private theorem band78LowPart173_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart173 ⟨⟨21/64,175/512⟩,⟨1/8,1/4⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart174_ok,band78LowPart175_ok⟩

private def band78LowPart176 : Tree := centroidTree%
  "1 1 134344629 134344561 a r 1 134344619 134344553 a r s r 134344627 s 134344513 134344493 s a"
private theorem band78LowPart176_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart176 ⟨⟨175/512,91/256⟩,⟨1/8,1/4⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart172 : Tree := .split .a band78LowPart173 band78LowPart176
private theorem band78LowPart172_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart172 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart173_ok,band78LowPart176_ok⟩

private def band78LowPart177 : Tree := centroidTree%
  "1 1 134344859 134344793 a r 1 134344851 134344785 a r s r 1 1 134344843 134344777 a r 134344851 s r s 134344743 134344727 s a 1 134344611 134344475 a r"
  "1 134344593 134344457 a r s a"
private theorem band78LowPart177_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart177 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart171 : Tree := .split .s band78LowPart172 band78LowPart177
private theorem band78LowPart171_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart171 ⟨⟨21/64,91/256⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart172_ok,band78LowPart177_ok⟩

private def band78LowPart178 : Tree := centroidTree%
  "1 134344377 134344241 a r 1 134344359 134344223 a r s 1 134344339 134344203 a r 134344357 s s 1 134344105 134343967 a r 134344121 s 134344101 s a"
private theorem band78LowPart178_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart178 ⟨⟨91/256,49/128⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart170 : Tree := .split .a band78LowPart171 band78LowPart178
private theorem band78LowPart170_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart170 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart171_ok,band78LowPart178_ok⟩

private def band78LowPart148 : Tree := .split .s band78LowPart149 band78LowPart170
private theorem band78LowPart148_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart148 ⟨⟨21/64,49/128⟩,⟨1/8,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart149_ok,band78LowPart170_ok⟩

private def band78LowPart146 : Tree := .split .r band78LowPart147 band78LowPart148
private theorem band78LowPart146_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart146 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart147_ok,band78LowPart148_ok⟩

private def band78LowPart184 : Tree := centroidTree%
  "6"
private theorem band78LowPart184_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart184 ⟨⟨21/64,175/512⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart187 : Tree := centroidTree%
  "6 6 6 6 134344393 a 6 134344393 a r s 6 6 134344393 a 6 134344393 a r s r 6 6 134344393 a 6 134344393 a r s 6 6"
  "134344393 a 6 134344393 a r s r r a s"
private theorem band78LowPart187_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart187 ⟨⟨175/512,357/1024⟩,⟨1/4,3/8⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart190 : Tree := centroidTree%
  "6 134344245 a 6 134344245 a r 134344295 134344295 a 134344295 134344295 a r s 6 134344245 a 6 134344245 a r 134344295 134344295 a 134344295 134344295 a r s r 6"
  "134344245 a 6 134344245 a r 134344295 134344295 a 134344295 134344295 a r s 6 134344245 a 6 134344245 a r 134344295 134344295 a 134344295 134344295 a r s r r"
private theorem band78LowPart190_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart190 ⟨⟨357/1024,721/2048⟩,⟨1/4,3/8⟩,⟨29/32,465/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart191 : Tree := centroidTree%
  "134344343 134344343 a 134344343 134344343 a r 134344393 134344393 a 134344393 134344393 a r s 134344343 134344343 a 134344343 134344343 a r 134344393 134344393 a 134344393 134344393 a r s r 134344343"
  "134344343 a 134344343 134344343 a r 134344393 134344393 a 134344393 134344393 a r s 134344343 134344343 a 134344343 134344343 a r 134344393 134344393 a 134344393 134344393 a r s r r"
private theorem band78LowPart191_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart191 ⟨⟨357/1024,721/2048⟩,⟨1/4,3/8⟩,⟨465/512,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart189 : Tree := .split .s band78LowPart190 band78LowPart191
private theorem band78LowPart189_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart189 ⟨⟨357/1024,721/2048⟩,⟨1/4,3/8⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart190_ok,band78LowPart191_ok⟩

private def band78LowPart192 : Tree := centroidTree%
  "134344245 134344245 a 134344245 134344245 a r 134344295 134344295 a 134344295 134344295 a r s 134344245 134344245 a 134344245 134344245 a r 134344295 134344295 a 134344295 134344295 a r s r 134344343"
  "134344393 s 134344343 134344393 s r s 134344245 134344245 a 134344245 134344245 a r 134344295 134344295 a 134344295 134344295 a r s 134344245 134344245 a 134344245 134344245 a r 134344295 134344295 a"
  "134344295 134344295 a r s r 134344343 134344393 s 134344343 134344393 s r s r"
private theorem band78LowPart192_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart192 ⟨⟨721/2048,91/256⟩,⟨1/4,3/8⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart188 : Tree := .split .a band78LowPart189 band78LowPart192
private theorem band78LowPart188_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart188 ⟨⟨357/1024,91/256⟩,⟨1/4,3/8⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart189_ok,band78LowPart192_ok⟩

private def band78LowPart186 : Tree := .split .a band78LowPart187 band78LowPart188
private theorem band78LowPart186_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart186 ⟨⟨175/512,91/256⟩,⟨1/4,3/8⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart187_ok,band78LowPart188_ok⟩

private def band78LowPart196 : Tree := centroidTree%
  "6 6 134344541 a 6 134344541 a r 134344591 134344591 a 134344591 134344591 a r s 6 134344541 a 6 134344541 a r 134344591 134344591 a 134344591 134344591 a r s r"
  "s"
private theorem band78LowPart196_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart196 ⟨⟨175/512,707/2048⟩,⟨1/4,5/16⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart197 : Tree := centroidTree%
  "134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s 134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s r 134344541"
  "134344541 a 134344541 134344541 a r 134344591 134344561 a 134344591 134344561 a r s 134344541 134344541 a 134344541 134344541 a r 134344591 134344561 a 134344591 134344561 a r s r s"
private theorem band78LowPart197_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart197 ⟨⟨707/2048,357/1024⟩,⟨1/4,5/16⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart195 : Tree := .split .a band78LowPart196 band78LowPart197
private theorem band78LowPart195_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart195 ⟨⟨175/512,357/1024⟩,⟨1/4,5/16⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart196_ok,band78LowPart197_ok⟩

private def band78LowPart198 : Tree := centroidTree%
  "134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s 134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s r 134344541"
  "s 134344483 134344473 s a"
private theorem band78LowPart198_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart198 ⟨⟨357/1024,91/256⟩,⟨1/4,5/16⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart194 : Tree := .split .a band78LowPart195 band78LowPart198
private theorem band78LowPart194_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart194 ⟨⟨175/512,91/256⟩,⟨1/4,5/16⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart195_ok,band78LowPart198_ok⟩

private def band78LowPart201 : Tree := centroidTree%
  "6 6 134344541 a 6 134344541 a r 134344591 134344591 a 134344591 134344591 a r s 6 134344541 a 6 134344541 a r 134344591 134344591 a 134344591 134344591 a r s r"
  "s"
private theorem band78LowPart201_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart201 ⟨⟨175/512,707/2048⟩,⟨5/16,3/8⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart202 : Tree := centroidTree%
  "134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s 134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s r 134344541"
  "134344541 a 134344541 134344541 a r 134344591 134344561 a 134344591 134344561 a r s 134344541 134344541 a 134344541 134344541 a r 134344591 134344561 a 134344591 134344561 a r s r s"
private theorem band78LowPart202_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart202 ⟨⟨707/2048,357/1024⟩,⟨5/16,3/8⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart200 : Tree := .split .a band78LowPart201 band78LowPart202
private theorem band78LowPart200_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart200 ⟨⟨175/512,357/1024⟩,⟨5/16,3/8⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart201_ok,band78LowPart202_ok⟩

private def band78LowPart203 : Tree := centroidTree%
  "134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s 134344443 134344443 a 134344443 134344443 a r 134344491 134344491 a 134344491 134344491 a r s r 134344541"
  "s 134344483 134344473 s a"
private theorem band78LowPart203_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart203 ⟨⟨357/1024,91/256⟩,⟨5/16,3/8⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart199 : Tree := .split .a band78LowPart200 band78LowPart203
private theorem band78LowPart199_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart199 ⟨⟨175/512,91/256⟩,⟨5/16,3/8⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart200_ok,band78LowPart203_ok⟩

private def band78LowPart193 : Tree := .split .r band78LowPart194 band78LowPart199
private theorem band78LowPart193_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart193 ⟨⟨175/512,91/256⟩,⟨1/4,3/8⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart194_ok,band78LowPart199_ok⟩

private def band78LowPart185 : Tree := .split .s band78LowPart186 band78LowPart193
private theorem band78LowPart185_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart185 ⟨⟨175/512,91/256⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart186_ok,band78LowPart193_ok⟩

private def band78LowPart183 : Tree := .split .a band78LowPart184 band78LowPart185
private theorem band78LowPart183_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart183 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart184_ok,band78LowPart185_ok⟩

private def band78LowPart207 : Tree := centroidTree%
  "2"
private theorem band78LowPart207_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart207 ⟨⟨21/64,343/1024⟩,⟨1/4,3/8⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart209 : Tree := centroidTree%
  "6"
private theorem band78LowPart209_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart209 ⟨⟨343/1024,693/2048⟩,⟨1/4,3/8⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart211 : Tree := centroidTree%
  "6 6 134344685 a 6 134344685 a r s 6 6 134344685 a 6 134344685 a r s r 6 6 134344685 a 6 134344685 a r s 6 6 134344685 a"
  "6 134344685 a r s r r"
private theorem band78LowPart211_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart211 ⟨⟨693/2048,175/512⟩,⟨1/4,3/8⟩,⟨117/128,469/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart212 : Tree := centroidTree%
  "134344713 134344679 a 134344713 134344679 a r 134344709 134344675 a 134344709 134344675 a r s 134344713 134344679 a 134344713 134344679 a r 134344709 134344675 a 134344709 134344675 a r s r 134344713"
  "134344679 a 134344713 134344679 a r 134344709 134344675 a 134344709 134344675 a r s 134344713 134344679 a 134344713 134344679 a r 134344709 134344675 a 134344709 134344675 a r s r r"
private theorem band78LowPart212_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart212 ⟨⟨693/2048,175/512⟩,⟨1/4,3/8⟩,⟨469/512,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart210 : Tree := .split .s band78LowPart211 band78LowPart212
private theorem band78LowPart210_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart210 ⟨⟨693/2048,175/512⟩,⟨1/4,3/8⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart211_ok,band78LowPart212_ok⟩

private def band78LowPart208 : Tree := .split .a band78LowPart209 band78LowPart210
private theorem band78LowPart208_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart208 ⟨⟨343/1024,175/512⟩,⟨1/4,3/8⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart209_ok,band78LowPart210_ok⟩

private def band78LowPart206 : Tree := .split .a band78LowPart207 band78LowPart208
private theorem band78LowPart206_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart206 ⟨⟨21/64,175/512⟩,⟨1/4,3/8⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart207_ok,band78LowPart208_ok⟩

private def band78LowPart214 : Tree := centroidTree%
  "6 6 6 6 134344791 a 6 134344791 a r s 6 6 134344791 a 6 134344791 a r s r 6 6 134344791 a 6 134344791 a r s 6 6"
  "134344791 a 6 134344791 a r s r r a s"
private theorem band78LowPart214_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart214 ⟨⟨21/64,343/1024⟩,⟨1/4,3/8⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart217 : Tree := centroidTree%
  "6 134344737 a 6 134344737 a r 134344765 134344733 a 134344765 134344733 a r s 6 134344737 a 6 134344737 a r 134344765 134344733 a 134344765 134344733 a r s r 6"
  "134344737 a 6 134344737 a r 134344765 134344733 a 134344765 134344733 a r s 6 134344737 a 6 134344737 a r 134344765 134344733 a 134344765 134344733 a r s r r"
private theorem band78LowPart217_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart217 ⟨⟨343/1024,693/2048⟩,⟨1/4,3/8⟩,⟨235/256,471/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart218 : Tree := centroidTree%
  "134344761 134344729 a 134344761 134344729 a r 134344765 s 134344761 134344729 a 134344761 134344729 a r 134344765 s r 134344761 134344729 a 134344761 134344729 a r 134344765 s 134344761 134344729 a 134344761"
  "134344729 a r 134344765 s r r"
private theorem band78LowPart218_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart218 ⟨⟨343/1024,693/2048⟩,⟨1/4,3/8⟩,⟨471/512,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart216 : Tree := .split .s band78LowPart217 band78LowPart218
private theorem band78LowPart216_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart216 ⟨⟨343/1024,693/2048⟩,⟨1/4,3/8⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart217_ok,band78LowPart218_ok⟩

private def band78LowPart219 : Tree := centroidTree%
  "134344713 134344709 s 134344713 134344705 134344671 a r 134344709 s r 134344703 s 134344705 134344671 a 134344705 134344671 a r 134344709 s 134344705 134344671 a 134344705 134344671 a r 134344709 s r"
  "134344703 s r"
private theorem band78LowPart219_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart219 ⟨⟨693/2048,175/512⟩,⟨1/4,3/8⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart215 : Tree := .split .a band78LowPart216 band78LowPart219
private theorem band78LowPart215_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart215 ⟨⟨343/1024,175/512⟩,⟨1/4,3/8⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart216_ok,band78LowPart219_ok⟩

private def band78LowPart213 : Tree := .split .a band78LowPart214 band78LowPart215
private theorem band78LowPart213_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart213 ⟨⟨21/64,175/512⟩,⟨1/4,3/8⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart214_ok,band78LowPart215_ok⟩

private def band78LowPart205 : Tree := .split .s band78LowPart206 band78LowPart213
private theorem band78LowPart205_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart205 ⟨⟨21/64,175/512⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart206_ok,band78LowPart213_ok⟩

private def band78LowPart224 : Tree := centroidTree%
  "134344639 134344623 a 134344639 134344623 a r 134344651 134344619 a 134344651 134344619 a r s 134344639 134344623 a 134344639 134344623 a r 134344651 134344619 a 134344651 134344619 a r s r 134344647"
  "134344613 a 134344647 134344613 a r 134344651 s 134344647 134344613 a 134344647 134344613 a r 134344651 s r s"
private theorem band78LowPart224_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart224 ⟨⟨175/512,707/2048⟩,⟨1/4,5/16⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart225 : Tree := centroidTree%
  "134344639 134344623 a 134344639 134344623 a r 134344651 134344619 a 134344651 134344619 a r s 134344639 134344623 a 134344639 134344623 a r 134344651 134344619 a 134344651 134344619 a r s r 134344647"
  "134344613 a 134344647 134344613 a r 134344651 s 134344647 134344613 a 134344647 134344613 a r 134344651 s r s"
private theorem band78LowPart225_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart225 ⟨⟨175/512,707/2048⟩,⟨5/16,3/8⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart223 : Tree := .split .r band78LowPart224 band78LowPart225
private theorem band78LowPart223_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart223 ⟨⟨175/512,707/2048⟩,⟨1/4,3/8⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart224_ok,band78LowPart225_ok⟩

private def band78LowPart226 : Tree := centroidTree%
  "134344647"
private theorem band78LowPart226_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart226 ⟨⟨175/512,707/2048⟩,⟨1/4,3/8⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart222 : Tree := .split .s band78LowPart223 band78LowPart226
private theorem band78LowPart222_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart222 ⟨⟨175/512,707/2048⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart223_ok,band78LowPart226_ok⟩

private def band78LowPart227 : Tree := centroidTree%
  "134344597 134344589 s 134344597 134344589 s r 134344579 s"
private theorem band78LowPart227_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart227 ⟨⟨707/2048,357/1024⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart221 : Tree := .split .a band78LowPart222 band78LowPart227
private theorem band78LowPart221_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart221 ⟨⟨175/512,357/1024⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart222_ok,band78LowPart227_ok⟩

private def band78LowPart228 : Tree := centroidTree%
  "134344531 134344465 a 134344531 134344465 a r 134344523 134344455 a 134344523 134344455 a r s 134344531 134344465 a 134344531 134344465 a r 134344523 134344455 a 134344523 134344455 a r s r 134344513"
  "134344447 a 134344513 134344447 a r 134344521 s 134344513 134344447 a 134344513 134344447 a r 134344521 134344503 134344437 a r s r s"
private theorem band78LowPart228_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart228 ⟨⟨357/1024,91/256⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart220 : Tree := .split .a band78LowPart221 band78LowPart228
private theorem band78LowPart220_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart220 ⟨⟨175/512,91/256⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart221_ok,band78LowPart228_ok⟩

private def band78LowPart204 : Tree := .split .a band78LowPart205 band78LowPart220
private theorem band78LowPart204_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart204 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart205_ok,band78LowPart220_ok⟩

private def band78LowPart182 : Tree := .split .s band78LowPart183 band78LowPart204
private theorem band78LowPart182_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart182 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart183_ok,band78LowPart204_ok⟩

private def band78LowPart231 : Tree := centroidTree%
  "134344295 134344393 s 134344295 134344393 s r 134344417 s 134344369 134344349 s a 134344295 134344235 a 134344295 134344235 a r 134344291 134344225 a 134344291 134344225 a r s 134344295 134344235 a 134344295"
  "134344235 a r 134344291 134344225 a 134344291 134344225 a r s r 134344281 134344215 a 134344281 134344215 a r 134344291 s 134344281 134344215 a 134344281 134344215 a r 134344291 s r s"
  "a"
private theorem band78LowPart231_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart231 ⟨⟨91/256,189/512⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart232 : Tree := centroidTree%
  "134344167 134344099 a 134344167 134344099 a r 134344175 s 134344167 134344099 a 134344167 134344099 a r 134344175 s r 134344165 s 134344049 a"
private theorem band78LowPart232_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart232 ⟨⟨189/512,49/128⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart230 : Tree := .split .a band78LowPart231 band78LowPart232
private theorem band78LowPart230_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart230 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart231_ok,band78LowPart232_ok⟩

private def band78LowPart233 : Tree := centroidTree%
  "134344397 134344331 a 134344397 134344331 a r 134344405 s 134344397 134344331 a 134344397 134344331 a r 134344405 s r 134344397 s 134344281 a 134344145 134344009 a 134344145 134344009 a r 134344125 134343987"
  "a 134344125 134343987 a r s a"
private theorem band78LowPart233_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart233 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart229 : Tree := .split .s band78LowPart230 band78LowPart233
private theorem band78LowPart229_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart229 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart230_ok,band78LowPart233_ok⟩

private def band78LowPart181 : Tree := .split .a band78LowPart182 band78LowPart229
private theorem band78LowPart181_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart181 ⟨⟨21/64,49/128⟩,⟨1/4,3/8⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart182_ok,band78LowPart229_ok⟩

private def band78LowPart240 : Tree := centroidTree%
  "6 6 134344843 a 6 134344843 a r 6 134344839 a 6 134344839 a r s 6 134344843 a 6 134344843 a r 6 134344839 a 6 134344839 a r s r"
  "s 6 6 134344843 a 6 134344843 a r 6 134344839 a 6 134344839 a r s 6 134344843 a 6 134344843 a r 6 134344839 a 6 134344839 a r s"
  "r s r"
private theorem band78LowPart240_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart240 ⟨⟨21/64,679/2048⟩,⟨1/4,3/8⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart241 : Tree := centroidTree%
  "134344877 134344873 s 134344877 134344873 s r 134344867 s 134344877 134344873 s 134344877 134344873 s r 134344867 s r"
private theorem band78LowPart241_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart241 ⟨⟨21/64,679/2048⟩,⟨1/4,3/8⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart239 : Tree := .split .s band78LowPart240 band78LowPart241
private theorem band78LowPart239_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart239 ⟨⟨21/64,679/2048⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart240_ok,band78LowPart241_ok⟩

private def band78LowPart242 : Tree := centroidTree%
  "134344819 134344787 a 134344819 134344787 a r 134344823 s 134344819 134344787 a 134344819 134344787 a r 134344823 s r 134344819 s 134344819 134344787 a 134344819 134344787 a r 134344823 s 134344819 134344787"
  "a 134344819 134344787 a r 134344823 s r 134344819 s r 134344811 s"
private theorem band78LowPart242_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart242 ⟨⟨679/2048,343/1024⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart238 : Tree := .split .a band78LowPart239 band78LowPart242
private theorem band78LowPart238_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart238 ⟨⟨21/64,343/1024⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart239_ok,band78LowPart242_ok⟩

private def band78LowPart243 : Tree := centroidTree%
  "134344761 134344695 a 134344761 134344695 a r 134344753 134344687 a 134344753 134344687 a r s 134344761 134344695 a 134344761 134344695 a r 134344753 134344687 a 134344753 134344687 a r s r 134344745"
  "134344677 a 134344745 134344677 a r 134344735 134344669 a 134344735 134344669 a r s 134344745 134344677 a 134344745 134344677 a r 134344735 134344669 a 134344735 134344669 a r s r s"
private theorem band78LowPart243_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart243 ⟨⟨343/1024,175/512⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart237 : Tree := .split .a band78LowPart238 band78LowPart243
private theorem band78LowPart237_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart237 ⟨⟨21/64,175/512⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart238_ok,band78LowPart243_ok⟩

private def band78LowPart244 : Tree := centroidTree%
  "134344629 134344561 a 134344629 134344561 a r 134344619 134344553 a 134344619 134344553 a r s 134344629 134344561 a 134344629 134344561 a r 134344619 134344553 a 134344619 134344553 a r s r 134344627"
  "s 134344513 134344493 s a"
private theorem band78LowPart244_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart244 ⟨⟨175/512,91/256⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart236 : Tree := .split .a band78LowPart237 band78LowPart244
private theorem band78LowPart236_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart236 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart237_ok,band78LowPart244_ok⟩

private def band78LowPart245 : Tree := centroidTree%
  "134344859 134344793 a 134344859 134344793 a r 134344851 134344785 a 134344851 134344785 a r s 134344859 134344793 a 134344859 134344793 a r 134344851 134344785 a 134344851 134344785 a r s r 134344843"
  "134344777 a 134344843 134344777 a r 134344851 s 134344843 134344777 a 134344843 134344777 a r 134344851 s r s 134344743 134344743 134344735 s r 134344727 s a 134344611 134344475 a 134344611 134344475"
  "a r 134344593 134344457 a 134344593 134344457 a r s a"
private theorem band78LowPart245_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart245 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart235 : Tree := .split .s band78LowPart236 band78LowPart245
private theorem band78LowPart235_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart235 ⟨⟨21/64,91/256⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart236_ok,band78LowPart245_ok⟩

private def band78LowPart246 : Tree := centroidTree%
  "134344377 134344241 a 134344377 134344241 a r 134344359 134344223 a 134344359 134344223 a r s 134344339 134344203 a 134344339 134344203 a r 134344357 s s 134344105 134343967 a 134344105 134343967 a r"
  "134344121 s 134344101 s a"
private theorem band78LowPart246_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart246 ⟨⟨91/256,49/128⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart234 : Tree := .split .a band78LowPart235 band78LowPart246
private theorem band78LowPart234_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart234 ⟨⟨21/64,49/128⟩,⟨1/4,3/8⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart235_ok,band78LowPart246_ok⟩

private def band78LowPart180 : Tree := .split .s band78LowPart181 band78LowPart234
private theorem band78LowPart180_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart180 ⟨⟨21/64,49/128⟩,⟨1/4,3/8⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart181_ok,band78LowPart234_ok⟩

private def band78LowPart252 : Tree := centroidTree%
  "6"
private theorem band78LowPart252_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart252 ⟨⟨21/64,175/512⟩,⟨3/8,7/16⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart254 : Tree := centroidTree%
  "6 6 6 6 134344393 a 134344393 r s 134344393 r a s 6 134344245 a 134344245 r 134344295 134344295 a 134344295 r s 134344295 r 134344343 134344343 a 134344343 r 134344393"
  "134344393 a 134344393 r s 134344393 r s 134344245 134344245 a 134344245 r 134344295 134344295 a 134344295 r s 134344295 r 134344343 134344343 a 134344343 r 134344393 s 134344393 r s a"
  "a"
private theorem band78LowPart254_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart254 ⟨⟨175/512,91/256⟩,⟨3/8,7/16⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart255 : Tree := centroidTree%
  "6 134344443 134344443 a 134344443 r 134344491 134344491 a 134344491 r s a 6 134344541 a 134344541 r 134344591 134344591 a 134344591 r s 134344541 134344541 a 134344541 r 134344591 134344561 a"
  "134344591 r s a s 134344443 134344443 a 134344443 r 134344491 134344491 a 134344491 r s 134344541 s 134344483 134344473 s a a 134344591 r"
private theorem band78LowPart255_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart255 ⟨⟨175/512,91/256⟩,⟨3/8,7/16⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart253 : Tree := .split .s band78LowPart254 band78LowPart255
private theorem band78LowPart253_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart253 ⟨⟨175/512,91/256⟩,⟨3/8,7/16⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart254_ok,band78LowPart255_ok⟩

private def band78LowPart251 : Tree := .split .a band78LowPart252 band78LowPart253
private theorem band78LowPart251_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart251 ⟨⟨21/64,91/256⟩,⟨3/8,7/16⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart252_ok,band78LowPart253_ok⟩

private def band78LowPart256 : Tree := centroidTree%
  "2 6 6 6 134344685 a 134344689 r s 134344713 134344679 a 134344721 r 134344717 s s a a 134344925 134344795 a s 134344639 134344623 a 134344639 r 134344651 134344619 a 134344659"
  "r s 134344647 134344613 a 134344655 r 134344651 s s 134344597 134344589 s a 134344531 134344465 a 134344523 134344455 a s a 134344663 134344531 a s a 134344593 r"
private theorem band78LowPart256_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart256 ⟨⟨21/64,91/256⟩,⟨3/8,7/16⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart250 : Tree := .split .s band78LowPart251 band78LowPart256
private theorem band78LowPart250_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart250 ⟨⟨21/64,91/256⟩,⟨3/8,7/16⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart251_ok,band78LowPart256_ok⟩

private def band78LowPart257 : Tree := centroidTree%
  "125701"
private theorem band78LowPart257_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart257 ⟨⟨21/64,91/256⟩,⟨7/16,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart249 : Tree := .split .r band78LowPart250 band78LowPart257
private theorem band78LowPart249_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart249 ⟨⟨21/64,91/256⟩,⟨3/8,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart250_ok,band78LowPart257_ok⟩

private def band78LowPart258 : Tree := centroidTree%
  "134344295 134344393 s 134344417 s 134344369 134344349 s a 134344295 134344235 a 134344295 r 134344291 134344225 a 134344309 r s 134344281 134344215 a 134344299 r 134344291 s s a 134344167 134344099 a"
  "134344185 r 134344175 s 134344165 s 134344049 a a 134344397 134344331 a 134344415 r 134344405 s 134344397 s 134344281 a 134344145 134344009 a 134344125 134343987 a s a s 125701 r"
private theorem band78LowPart258_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart258 ⟨⟨91/256,49/128⟩,⟨3/8,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart248 : Tree := .split .a band78LowPart249 band78LowPart258
private theorem band78LowPart248_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart248 ⟨⟨21/64,49/128⟩,⟨3/8,1/2⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart249_ok,band78LowPart258_ok⟩

private def band78LowPart259 : Tree := centroidTree%
  "134345003 134344481 a"
private theorem band78LowPart259_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart259 ⟨⟨21/64,49/128⟩,⟨3/8,1/2⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart247 : Tree := .split .s band78LowPart248 band78LowPart259
private theorem band78LowPart247_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart247 ⟨⟨21/64,49/128⟩,⟨3/8,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart248_ok,band78LowPart259_ok⟩

private def band78LowPart179 : Tree := .split .r band78LowPart180 band78LowPart247
private theorem band78LowPart179_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart179 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart180_ok,band78LowPart247_ok⟩

private def band78LowPart145 : Tree := .split .r band78LowPart146 band78LowPart179
private theorem band78LowPart145_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart145 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart146_ok,band78LowPart179_ok⟩

private def band78LowPart261 : Tree := centroidTree%
  "6 1 134343913 134343775 a r 1 134343891 134343753 a r s r 6 134343907 134343887 s r s 1 a 1 a 1 1 a s"
private theorem band78LowPart261_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart261 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart262 : Tree := centroidTree%
  "134343913 134343775 a 134343913 134343775 a r 134343891 134343753 a 134343891 134343753 a r s 134343913 134343775 a 134343429 r 134343891 134343753 a 125385 r s r 134343907 134343887 s 134343907 125067"
  "r 134343887 s r s 134343865 s 134343675 134343653 s 134343675 134343653 s r 134343631 s 134343587 s a 134343397 134343115 a 134343397 134343115 a r 134343349 134343065 a 134343349 134343065 a"
  "r s 134343303 134343015 a 134343383 r 134343257 134342967 a 134343337 r s s a"
private theorem band78LowPart262_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart262 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart260 : Tree := .split .r band78LowPart261 band78LowPart262
private theorem band78LowPart260_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart260 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart261_ok,band78LowPart262_ok⟩

private def band78LowPart144 : Tree := .split .a band78LowPart145 band78LowPart260
private theorem band78LowPart144_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart144 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart145_ok,band78LowPart260_ok⟩

private def band78LowPart263 : Tree := centroidTree%
  "121631"
private theorem band78LowPart263_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart263 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart143 : Tree := .split .r band78LowPart144 band78LowPart263
private theorem band78LowPart143_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart143 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart144_ok,band78LowPart263_ok⟩

private def band78LowPart45 : Tree := .split .s band78LowPart46 band78LowPart143
private theorem band78LowPart45_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart45 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart46_ok,band78LowPart143_ok⟩

private def band78LowPart11 : Tree := .split .a band78LowPart12 band78LowPart45
private theorem band78LowPart11_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart12_ok,band78LowPart45_ok⟩

private def band78LowPart268 : Tree := centroidTree%
  "2"
private theorem band78LowPart268_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart268 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart272 : Tree := centroidTree%
  "2 1 2 2 2 1 2 134345369 a 2 134345369 a r 6 134345363 a 6 134345363 a r s r a s a r s"
private theorem band78LowPart272_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart272 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart274 : Tree := centroidTree%
  "1"
private theorem band78LowPart274_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart274 ⟨⟨77/256,21/64⟩,⟨0,1/8⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart277 : Tree := centroidTree%
  "1 2 2 134345155 a 2 134345155 a r 6 134345147 a 6 134345147 a r s a r 2 1 2 134345263 a 2 134345263 a r r s 1 134345205"
  "134345139 a 134345205 134345139 a r 134345197 134345133 a 134345197 134345133 a r s r a s"
private theorem band78LowPart277_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart277 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart278 : Tree := centroidTree%
  "1 134345089 1 a 134345089 134345025 a r 134345083 1 a 134345083 134345017 a r s r 1 1 134345075 134345009 a r 1 134345067 134345001 a r s r s 1"
  "1 134344959 134344893 a r 134344967 s r 134344959 s a"
private theorem band78LowPart278_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart278 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart276 : Tree := .split .a band78LowPart277 band78LowPart278
private theorem band78LowPart276_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart276 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart277_ok,band78LowPart278_ok⟩

private def band78LowPart279 : Tree := centroidTree%
  "1 6 134345255 a 6 134345255 a r 134345313 134345247 a 134345313 134345247 a r s r 1 134345305 134345241 a 134345305 134345241 a r 134345297 1 a 134345297 134345233 a r"
  "s r s 1 134345189 1 a 134345189 134345125 a r 134345183 1 a 134345183 134345117 a r s r 1 134345191 134345183 s r s a 1 134345075 134344943 a r"
  "1 134345059 134344927 a r s a"
private theorem band78LowPart279_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart279 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart275 : Tree := .split .s band78LowPart276 band78LowPart279
private theorem band78LowPart275_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart275 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart276_ok,band78LowPart279_ok⟩

private def band78LowPart273 : Tree := .split .r band78LowPart274 band78LowPart275
private theorem band78LowPart273_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart273 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart274_ok,band78LowPart275_ok⟩

private def band78LowPart271 : Tree := .split .a band78LowPart272 band78LowPart273
private theorem band78LowPart271_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart271 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart272_ok,band78LowPart273_ok⟩

private def band78LowPart281 : Tree := centroidTree%
  "1"
private theorem band78LowPart281_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart281 ⟨⟨35/128,21/64⟩,⟨0,1/8⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart284 : Tree := centroidTree%
  "2 1 2 2 134345477 a 2 134345477 a r s r 1 6 134345471 a 6 134345471 a r 134345527 134345463 a 134345527 134345463 a r s r s 1 134345419"
  "134345355 a 134345419 134345355 a r 134345413 134345349 a 134345413 134345349 a r s r 1 134345405 134345341 a 134345405 134345341 a r 134345413 s r s a a"
private theorem band78LowPart284_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart284 ⟨⟨35/128,77/256⟩,⟨1/8,1/4⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart285 : Tree := centroidTree%
  "2 1 2 2 2093589 a 2 2093589 a r s r s 1 2 136704675 a 2 136704675 a r 6 136704687 a 6 136704687 a r s r 1 136573603"
  "136704697 a 136573603 136704697 a r 136704841 s r s a 1 134345521 134345457 a 134345521 134345457 a r 134345529 134345513 134345449 a r s r 134345521 s 134345407 a a"
private theorem band78LowPart285_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart285 ⟨⟨35/128,77/256⟩,⟨1/8,1/4⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart283 : Tree := .split .s band78LowPart284 band78LowPart285
private theorem band78LowPart283_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart283 ⟨⟨35/128,77/256⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart284_ok,band78LowPart285_ok⟩

private def band78LowPart286 : Tree := centroidTree%
  "1 134345291 1 a 134345291 134345225 a r 134345299 s r 134345291 s 134345277 s 134345175 134345145 s a 1 134345043 134344911 a r 1 134345029 134344895 a r s 1 134345013"
  "134344879 a r 134345029 s s a"
private theorem band78LowPart286_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart286 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart282 : Tree := .split .a band78LowPart283 band78LowPart286
private theorem band78LowPart282_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart282 ⟨⟨35/128,21/64⟩,⟨1/8,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart283_ok,band78LowPart286_ok⟩

private def band78LowPart280 : Tree := .split .r band78LowPart281 band78LowPart282
private theorem band78LowPart280_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart280 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart281_ok,band78LowPart282_ok⟩

private def band78LowPart270 : Tree := .split .s band78LowPart271 band78LowPart280
private theorem band78LowPart270_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart270 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart271_ok,band78LowPart280_ok⟩

private def band78LowPart289 : Tree := centroidTree%
  "2 2 2 2 2 134345369 a 2 134345369 a r 6 134345363 a 6 134345363 a r s 2 134345369 a 134344955 r 6 134345363 a 127063 r s r a"
  "s a 126019 r s"
private theorem band78LowPart289_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart289 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart293 : Tree := centroidTree%
  "2 6 134345155 134345147 s 6 134345151 s 134345155 r 134345147 s r a a 2 2 134345263 a 2 134345263 a r 2 134345263 a 134345341 r r s 134345205 134345139"
  "a 134345205 134345139 a r 134345197 134345133 a 134345197 134345133 a r s 134345205 134345139 a 134345219 r 134345197 134345133 a 134345213 r s r a s"
private theorem band78LowPart293_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart293 ⟨⟨77/256,161/512⟩,⟨1/4,3/8⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart294 : Tree := centroidTree%
  "134345089 134345025 a 134345089 134345025 a r 134345083 134345017 a 134345083 134345017 a r s 134345089 134345025 a 134345105 r 134345083 134345017 a 134345097 r s r 134345075 134345009 a 134345075 134345009"
  "a r 134345067 134345001 a 134345067 134345001 a r s 134345075 134345009 a 134345089 r 134345067 134345001 a 134345083 r s r s 134344959 134344893 a 134344959 134344893 a r 134344967 s"
  "134344959 134344893 a 134344975 r 134344967 s r 134344959 s a"
private theorem band78LowPart294_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart294 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart292 : Tree := .split .a band78LowPart293 band78LowPart294
private theorem band78LowPart292_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart292 ⟨⟨77/256,21/64⟩,⟨1/4,3/8⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart293_ok,band78LowPart294_ok⟩

private def band78LowPart295 : Tree := centroidTree%
  "126633"
private theorem band78LowPart295_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart295 ⟨⟨77/256,21/64⟩,⟨3/8,1/2⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart291 : Tree := .split .r band78LowPart292 band78LowPart295
private theorem band78LowPart291_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart291 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart292_ok,band78LowPart295_ok⟩

private def band78LowPart299 : Tree := centroidTree%
  "6 134345255 a 6 134345255 a r 134345313 134345247 a 134345313 134345247 a r s 6 134345255 a 134345269 r 134345313 134345247 a 134345103 r s r 134345305 134345241 a 134345305 134345241"
  "a r 134345297 134345233 a 134345297 134345233 a r s 134345305 134345241 a 134344955 r 134345297 134345233 a 134344791 r s r s"
private theorem band78LowPart299_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart299 ⟨⟨77/256,315/1024⟩,⟨1/4,3/8⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart300 : Tree := centroidTree%
  "134345189 134345125 a 134345189 134345125 a r 134345183 134345117 a 134345183 134345117 a r s 134345189 134345125 a 134345205 r 134345183 134345117 a 134345103 r s r 134345191 134345183 s 134345191 134345183"
  "s r s"
private theorem band78LowPart300_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart300 ⟨⟨315/1024,161/512⟩,⟨1/4,3/8⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart298 : Tree := .split .a band78LowPart299 band78LowPart300
private theorem band78LowPart298_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart298 ⟨⟨77/256,161/512⟩,⟨1/4,3/8⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart299_ok,band78LowPart300_ok⟩

private def band78LowPart301 : Tree := centroidTree%
  "134345075 134345075 134345067 s r 134345059 s 134344943 a"
private theorem band78LowPart301_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart301 ⟨⟨161/512,21/64⟩,⟨1/4,3/8⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart297 : Tree := .split .a band78LowPart298 band78LowPart301
private theorem band78LowPart297_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart297 ⟨⟨77/256,21/64⟩,⟨1/4,3/8⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart298_ok,band78LowPart301_ok⟩

private def band78LowPart302 : Tree := centroidTree%
  "126019"
private theorem band78LowPart302_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart302 ⟨⟨77/256,21/64⟩,⟨3/8,1/2⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart296 : Tree := .split .r band78LowPart297 band78LowPart302
private theorem band78LowPart296_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart296 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart297_ok,band78LowPart302_ok⟩

private def band78LowPart290 : Tree := .split .s band78LowPart291 band78LowPart296
private theorem band78LowPart290_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart290 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart291_ok,band78LowPart296_ok⟩

private def band78LowPart288 : Tree := .split .a band78LowPart289 band78LowPart290
private theorem band78LowPart288_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart288 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart289_ok,band78LowPart290_ok⟩

private def band78LowPart305 : Tree := centroidTree%
  "2 2 2 134345477 a 2 134345477 a r s 134345561 r 6 134345471 a 6 134345471 a r 134345527 134345463 a 134345527 134345463 a r s 134345549 r s 134345419 134345355"
  "a 134345419 134345355 a r 134345413 134345349 a 134345413 134345349 a r s 134345435 r 134345405 134345341 a 134345405 134345341 a r 134345413 s 134345421 r s a a 125385 r"
private theorem band78LowPart305_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart305 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart306 : Tree := centroidTree%
  "2 2 2 2093589 a 136311447 r s 127359 r s 2 136704675 a 2 136704675 a r 6 136704687 a 6 136704687 a r s 134345399 r 136573603 136704697 a 136573603"
  "136704697 a r 136704841 s 127359 r s a 134345521 134345457 a 134345521 134345457 a r 134345513 134345449 a 134345513 134345449 a r s 134345399 r 134345521 134345087 r s 134345407 134345393"
  "s a a 124747 r"
private theorem band78LowPart306_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart306 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart304 : Tree := .split .s band78LowPart305 band78LowPart306
private theorem band78LowPart304_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart304 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart305_ok,band78LowPart306_ok⟩

private def band78LowPart307 : Tree := centroidTree%
  "134345291 134345225 a 134345291 134345225 a r 134345299 s 134345305 r 134345291 s 125385 r 134345277 s 134345175 134345145 s a 134345043 134344911 a 134345043 134344911 a r 134345029 134344895 a 134345059"
  "r s 125385 r 134345013 134344879 a 134345045 r 134345029 s 124747 r s a"
private theorem band78LowPart307_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart307 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart303 : Tree := .split .a band78LowPart304 band78LowPart307
private theorem band78LowPart303_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart303 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart304_ok,band78LowPart307_ok⟩

private def band78LowPart287 : Tree := .split .s band78LowPart288 band78LowPart303
private theorem band78LowPart287_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart287 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart288_ok,band78LowPart303_ok⟩

private def band78LowPart269 : Tree := .split .r band78LowPart270 band78LowPart287
private theorem band78LowPart269_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart269 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart270_ok,band78LowPart287_ok⟩

private def band78LowPart267 : Tree := .split .a band78LowPart268 band78LowPart269
private theorem band78LowPart267_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart267 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart268_ok,band78LowPart269_ok⟩

private def band78LowPart308 : Tree := centroidTree%
  "118983"
private theorem band78LowPart308_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart308 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart266 : Tree := .split .r band78LowPart267 band78LowPart308
private theorem band78LowPart266_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart266 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart267_ok,band78LowPart308_ok⟩

private def band78LowPart312 : Tree := centroidTree%
  "2 2 2 0 a 2 783041 a r s s 2 6 a 2 6 a s 6 6 a 0 s s 1176303 2 1 2 1700365 a r s"
  "1 1438191 1700383 a r 1 1438209 1700403 a r s s 1 1438227 1700421 a r 1 1438245 135918169 a r s 135918429 135918447 s s s a r a"
private theorem band78LowPart312_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart312 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart313 : Tree := centroidTree%
  "1 136311467 136311487 s 136311527 s 136704883 134345611 s a 1 134345509 134345379 a r 1 134345495 134345365 a r s 1 134345481 134345351 a r 134345497 s s a 1 134345249"
  "134345115 a r 134345263 s 134345249 s 134345013 a a 1 136311545 134345585 a r 134345727 s 134345715 s 134345483 134345457 s a 134345221 1 a 1 s a s r"
private theorem band78LowPart313_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart313 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart311 : Tree := .split .a band78LowPart312 band78LowPart313
private theorem band78LowPart311_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart311 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart312_ok,band78LowPart313_ok⟩

private def band78LowPart315 : Tree := centroidTree%
  "2 135001183 s 2 2 2 1700365 a 126733 r s 1438191 1700383 a 126417 r 135918377 126101 r s s a 1176271 135918411 a 134345269 s s 124107 r a"
private theorem band78LowPart315_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart315 ⟨⟨7/32,35/128⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart316 : Tree := centroidTree%
  "136311457 136311467 s 127047 r 136311487 s 136704861 136704883 s a 134345509 134345379 a 127047 r 134345495 134345365 a 126733 r s a 136311507 136704903 a 126417 r 136311527 134345597 a 126101"
  "r s 134345481 134345351 a 126417 r 134345497 s a s 134345249 134345115 a 134344775 r 134345263 s 134345249 s 134345013 a a 134345739 134345483 a 134345269 s 134345221 134344953 a 134345253"
  "s a s 124107 r"
private theorem band78LowPart316_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart316 ⟨⟨35/128,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart314 : Tree := .split .a band78LowPart315 band78LowPart316
private theorem band78LowPart314_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart314 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart315_ok,band78LowPart316_ok⟩

private def band78LowPart310 : Tree := .split .r band78LowPart311 band78LowPart314
private theorem band78LowPart310_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart310 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart311_ok,band78LowPart314_ok⟩

private def band78LowPart317 : Tree := centroidTree%
  "116291"
private theorem band78LowPart317_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart317 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart309 : Tree := .split .r band78LowPart310 band78LowPart317
private theorem band78LowPart309_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart309 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart310_ok,band78LowPart317_ok⟩

private def band78LowPart265 : Tree := .split .s band78LowPart266 band78LowPart309
private theorem band78LowPart265_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart265 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart266_ok,band78LowPart309_ok⟩

private def band78LowPart321 : Tree := centroidTree%
  "1 1 134344843 134344709 a 134344827 134344693 a s 134344809 134344675 a 134344793 134344659 a s s 134344575 134344439 a 134344557 134344421 a s 134344573 s a 134344337 1 a 1 1"
  "a s a 134344809 134344793 s 134344777 s 134344539 a 1 a s r r 1 a"
private theorem band78LowPart321_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart321 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart324 : Tree := centroidTree%
  "134344843 134344709 a 134344843 134344709 a r 134344827 134344693 a 134344827 134344693 a r s 134344361 r 134344809 134344675 a 134344809 134344675 a r 134344793 134344659 a 134344793 134344659 a r s"
  "126019 r s 134344575 134344439 a 134344575 134344439 a r 134344557 134344421 a 134344557 134344421 a r s 134344361 r 134344573 126019 r s a 134344337 134344063 a 134344361 r 134344301 134344023"
  "a 134343747 r s a"
private theorem band78LowPart324_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart324 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart325 : Tree := centroidTree%
  "134344809 134344793 s 125385 r 134344777 s 134344539 a 134344263 134343983 a 125385 r 134344227 134343943 a 124747 r s a"
private theorem band78LowPart325_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart325 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart323 : Tree := .split .s band78LowPart324 band78LowPart325
private theorem band78LowPart323_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart323 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart324_ok,band78LowPart325_ok⟩

private def band78LowPart326 : Tree := centroidTree%
  "134343783 134343499 a 134343857 r 134343741 134343453 a 134343747 r s 134343775 s 134343291 134343199 s a"
private theorem band78LowPart326_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart326 ⟨⟨49/128,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart322 : Tree := .split .a band78LowPart323 band78LowPart326
private theorem band78LowPart322_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart322 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart323_ok,band78LowPart326_ok⟩

private def band78LowPart320 : Tree := .split .r band78LowPart321 band78LowPart322
private theorem band78LowPart320_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart320 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart321_ok,band78LowPart322_ok⟩

private def band78LowPart327 : Tree := centroidTree%
  "118983"
private theorem band78LowPart327_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart327 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart319 : Tree := .split .r band78LowPart320 band78LowPart327
private theorem band78LowPart319_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart319 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart320_ok,band78LowPart327_ok⟩

private def band78LowPart328 : Tree := centroidTree%
  "1 134344743 134344469 a 124107 r 134344711 134344433 a 123463 r s 134344679 134344399 a 122815 r 134344713 s s 134344261 134344223 s 134344187 s a r 1 134343693 134343107 a r"
  "1 134343611 134343015 a r s a 116291 r"
private theorem band78LowPart328_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart328 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart318 : Tree := .split .s band78LowPart319 band78LowPart328
private theorem band78LowPart318_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart318 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart319_ok,band78LowPart328_ok⟩

private def band78LowPart264 : Tree := .split .a band78LowPart265 band78LowPart318
private theorem band78LowPart264_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart264 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart265_ok,band78LowPart318_ok⟩

private def band78LowPart10 : Tree := .split .s band78LowPart11 band78LowPart264
private theorem band78LowPart10_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart11_ok,band78LowPart264_ok⟩

private def band78LowPart8 : Tree := .split .a band78LowPart9 band78LowPart10
private theorem band78LowPart8_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart9_ok,band78LowPart10_ok⟩

private def band78LowPart6 : Tree := .split .s band78LowPart7 band78LowPart8
private theorem band78LowPart6_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart7_ok,band78LowPart8_ok⟩

private def band78LowPart333 : Tree := centroidTree%
  "121543 119823 121543 120689 121543 1 121117 121543 134339271 a 121543 134339271 a r s r a s a s a"
private theorem band78LowPart333_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart333 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart336 : Tree := centroidTree%
  "123223 122389 123223 1 122807 123223 134340951 a 123223 134340951 a r s r a s a"
private theorem band78LowPart336_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart336 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart339 : Tree := centroidTree%
  "124049 124049 1 123637 123843 134341777 s 123843 134341777 s r s r a a"
private theorem band78LowPart339_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart339 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,55/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart341 : Tree := centroidTree%
  "1 124457 1 a r 6 1 1 1 a r 1 s r 1 a s 1 a"
private theorem band78LowPart341_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart341 ⟨⟨7/16,63/128⟩,⟨0,1/4⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart343 : Tree := centroidTree%
  "124457 124661 134342389 a 124661 134342389 a r 134342591 134342591 a 134342591 134342591 a r s 124661 134342389 a 124661 134342389 a r 134342591 134342591 a 134342591 134342591 a r s r"
  "s 124253 124457 134342185 a 124457 134342185 a r s 124253 124457 134342185 a 124457 134342185 a r s r 134342389 134342389 a 134342389 134342389 a r 134342591 s 134342389 134342389 a"
  "134342389 134342389 a r 134342591 s r s a"
private theorem band78LowPart343_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart343 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart344 : Tree := centroidTree%
  "134341981 134342185 s 134341981 134342185 s r 134342529 s 134342305 a"
private theorem band78LowPart344_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart344 ⟨⟨119/256,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart342 : Tree := .split .a band78LowPart343 band78LowPart344
private theorem band78LowPart342_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart342 ⟨⟨7/16,63/128⟩,⟨1/4,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart343_ok,band78LowPart344_ok⟩

private def band78LowPart340 : Tree := .split .r band78LowPart341 band78LowPart342
private theorem band78LowPart340_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart340 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨55/64,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart341_ok,band78LowPart342_ok⟩

private def band78LowPart338 : Tree := .split .s band78LowPart339 band78LowPart340
private theorem band78LowPart338_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart338 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart339_ok,band78LowPart340_ok⟩

private def band78LowPart345 : Tree := centroidTree%
  "1 123637 134341777 s r 134342023 s 134341777 134341737 s a 1 134341365 134341295 a 134341365 134341295 a r 134341515 134341225 a 134341515 134341225 a r s r 1 134341447 134341157 a"
  "134341447 134341157 a r 134341477 s r s a"
private theorem band78LowPart345_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart345 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart337 : Tree := .split .a band78LowPart338 band78LowPart345
private theorem band78LowPart337_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart337 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart338_ok,band78LowPart345_ok⟩

private def band78LowPart335 : Tree := .split .s band78LowPart336 band78LowPart337
private theorem band78LowPart335_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart335 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart336_ok,band78LowPart337_ok⟩

private def band78LowPart347 : Tree := centroidTree%
  "122389 1 121967 122389 134340117 a 122389 134340117 a r s r a 1 122807 134340535 a 122807 134340535 a r 134340951 134340791 a 134340951 134340791 a r s r 1 134340535"
  "134340291 a 134340535 134340291 a r 134340605 s r a s 1 134341007 134340717 a 134341007 134340717 a r 134341035 s r 134340965 s 134340529 134340375 s a s"
private theorem band78LowPart347_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart347 ⟨⟨35/64,77/128⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart348 : Tree := centroidTree%
  "1 121967 134339695 a 121967 134339695 a r 134340117 s r 134340105 s 1 134339695 134339609 s r 134339521 s a 1 134339941 134339347 a r 1 134339777 134339171 a r s"
  "s"
private theorem band78LowPart348_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart348 ⟨⟨77/128,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart346 : Tree := .split .a band78LowPart347 band78LowPart348
private theorem band78LowPart346_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart346 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart347_ok,band78LowPart348_ok⟩

private def band78LowPart334 : Tree := .split .a band78LowPart335 band78LowPart346
private theorem band78LowPart334_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart334 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart335_ok,band78LowPart346_ok⟩

private def band78LowPart332 : Tree := .split .s band78LowPart333 band78LowPart334
private theorem band78LowPart332_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart332 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart333_ok,band78LowPart334_ok⟩

private def band78LowPart350 : Tree := centroidTree%
  "119823 120689 1 134338845 134339209 s r s 1 120257 134338417 s r 134338727 s a s 119823 118945 1 119385 134337551 s r s a 1 134337985 134338251 s r 134338145"
  "s 134337779 134337559 s a s a 118945 134337431 s 1 118503 134336673 s r 134336855 s a 1 134337197 118883 a r 1 119237 118641 a r s s 134336533 134336277"
  "s 118293 s 134335961 117699 s a a a"
private theorem band78LowPart350_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart350 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart351 : Tree := centroidTree%
  "134339117 134338931 s 134338743 s 134338529 120407 s a 1 134337937 119611 a r 1 119999 119389 a r s 134337763 134337559 s s a 1 119005 118397 a r 134336757 s"
  "118801 s 118047 a a"
private theorem band78LowPart351_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart351 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart349 : Tree := .split .s band78LowPart350 band78LowPart351
private theorem band78LowPart349_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart349 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart350_ok,band78LowPart351_ok⟩

private def band78LowPart331 : Tree := .split .a band78LowPart332 band78LowPart349
private theorem band78LowPart331_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart331 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart332_ok,band78LowPart349_ok⟩

private def band78LowPart357 : Tree := centroidTree%
  "1 134342795 134342795 a 134342795 134342795 a r 134342995 s 134342795 134342795 a 134342795 134342795 a r 134342995 s r 134342983 s r 134342755 a 1 134342473 134342187 a 134342473 134342187 a"
  "r 134342417 134342127 a 134342417 134342127 a r s r a 1 134342931 134342647 a 134342931 134342647 a r 134342879 134342593 a 134342879 134342593 a r s r 1 134342359 134342069 a"
  "134342359 134342069 a r 134342393 s r a s"
private theorem band78LowPart357_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart357 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart358 : Tree := centroidTree%
  "1 134342829 134342539 a 134342829 134342539 a r 134342777 134342485 a 134342777 134342485 a r s r 134342811 s 134342337 134342225 s a"
private theorem band78LowPart358_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart358 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart356 : Tree := .split .s band78LowPart357 band78LowPart358
private theorem band78LowPart356_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart356 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart357_ok,band78LowPart358_ok⟩

private def band78LowPart359 : Tree := centroidTree%
  "1 134341899 134341607 a 134341899 134341607 a r 134341931 s r 134341869 s 134341411 134341279 s a 1 134341749 134341147 a r 1 134341627 134341015 a r s s"
private theorem band78LowPart359_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart359 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart355 : Tree := .split .a band78LowPart356 band78LowPart359
private theorem band78LowPart355_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart355 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart356_ok,band78LowPart359_ok⟩

private def band78LowPart360 : Tree := centroidTree%
  "1 134340821 134340221 a r 1 134340679 134340069 a r s 1 134340537 122187 a r 134340603 s s 1 134339613 121269 a r 134339671 s 134339509 s a"
private theorem band78LowPart360_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart360 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart354 : Tree := .split .a band78LowPart355 band78LowPart360
private theorem band78LowPart354_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart354 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart355_ok,band78LowPart360_ok⟩

private def band78LowPart361 : Tree := centroidTree%
  "1 134342709 134342113 a r 1 134342609 134342003 a r s 1 134342507 134341891 a r 134342581 s s 1 134341505 134340883 a r 134341577 s 134341459 s a 134340463 134339189 a"
  "134340185 134338869 a s a"
private theorem band78LowPart361_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart361 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart353 : Tree := .split .s band78LowPart354 band78LowPart361
private theorem band78LowPart353_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart353 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart354_ok,band78LowPart361_ok⟩

private def band78LowPart362 : Tree := centroidTree%
  "134338607 119625 a 120515 119217 a s 118347 117045 a 117891 116543 a s a 120151 118807 a 119787 118399 a s 117437 1 a 0 s a s"
private theorem band78LowPart362_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart362 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart352 : Tree := .split .a band78LowPart353 band78LowPart362
private theorem band78LowPart352_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart352 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart353_ok,band78LowPart362_ok⟩

private def band78LowPart330 : Tree := .split .s band78LowPart331 band78LowPart352
private theorem band78LowPart330_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart330 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart331_ok,band78LowPart352_ok⟩

private def band78LowPart365 : Tree := centroidTree%
  "121543 119823 121543 120689 121543 121117 121543 134339271 a 120175 r s a s a s a 123223 122389 123223 134340951 a s a 122389 121967 122389 134340117 a s a 134340951"
  "134340681 a s 121967 134339695 a 134340117 s 134340105 s 134339695 134339609 s 134339521 s a a 134340951 r a 119509 r 134342591 134341653 a s s 112253 r"
private theorem band78LowPart365_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart365 ⟨⟨7/16,21/32⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart368 : Tree := centroidTree%
  "119823 119823 118945 119385 134337551 s s a a 120689 134338845 134339209 s s 120257 134338417 s 134338727 s a 134337985 134338251 s 134338145 s 134337779 134337559 s a a 134339271 r"
  "s 118945 134337431 s 118503 134336673 s 134336855 s a 134336533 134335961 a 134336277 117965 a s a 134337197 118883 a 119237 118641 a s 118293 117699 a 118037 117431 a s"
  "a s a"
private theorem band78LowPart368_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart368 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart369 : Tree := centroidTree%
  "134339117 134338529 a 134339153 s 134337937 119611 a 134337967 s a 119005 118397 a 134336757 s 118047 a a 134340465 r 134337237 r 134340145 s"
private theorem band78LowPart369_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart369 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart367 : Tree := .split .s band78LowPart368 band78LowPart369
private theorem band78LowPart367_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart367 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart368_ok,band78LowPart369_ok⟩

private def band78LowPart370 : Tree := centroidTree%
  "112253"
private theorem band78LowPart370_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart370 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart366 : Tree := .split .r band78LowPart367 band78LowPart370
private theorem band78LowPart366_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart366 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart367_ok,band78LowPart370_ok⟩

private def band78LowPart364 : Tree := .split .a band78LowPart365 band78LowPart366
private theorem band78LowPart364_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart364 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart365_ok,band78LowPart366_ok⟩

private def band78LowPart371 : Tree := centroidTree%
  "134341937 134339823 a"
private theorem band78LowPart371_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart371 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart363 : Tree := .split .s band78LowPart364 band78LowPart371
private theorem band78LowPart363_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart363 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart364_ok,band78LowPart371_ok⟩

private def band78LowPart329 : Tree := .split .r band78LowPart330 band78LowPart363
private theorem band78LowPart329_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart329 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart330_ok,band78LowPart363_ok⟩

private def band78LowPart5 : Tree := .split .a band78LowPart6 band78LowPart329
private theorem band78LowPart5_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart6_ok,band78LowPart329_ok⟩

private def band78LowPart3 : Tree := .split .s band78LowPart4 band78LowPart5
private theorem band78LowPart3_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart4_ok,band78LowPart5_ok⟩

private def band78LowPart375 : Tree := centroidTree%
  "110485"
private theorem band78LowPart375_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart375 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,5/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart377 : Tree := centroidTree%
  "114381 116245 117157 1 134335665 67226235 a r 134335665 67226235 a 99095 r r s 1 67225969 67225407 a r 1 116801 116227 a r s 67225969 67225407 a 96499 r 116801"
  "116227 a 100773 r s r a s 67225109 67225111 67224789 s 67225111 67224789 s r s 67224183 67224333 s 67224183 67224333 s r 67223985 s a a s"
private theorem band78LowPart377_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart377 ⟨⟨7/8,35/32⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart378 : Tree := centroidTree%
  "67223245 67221325 67222233 67221169 a 67222233 67221169 a r s a 67223591 67222495 a 67223591 67222495 a r 113985 112837 a 113985 112837 a r s 67221389 1 a 67221389 111411 a"
  "r 67221131 s a s"
private theorem band78LowPart378_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart378 ⟨⟨35/32,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart376 : Tree := .split .a band78LowPart377 band78LowPart378
private theorem band78LowPart376_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart376 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨5/8,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart377_ok,band78LowPart378_ok⟩

private def band78LowPart374 : Tree := .split .s band78LowPart375 band78LowPart376
private theorem band78LowPart374_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart374 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart375_ok,band78LowPart376_ok⟩

private def band78LowPart379 : Tree := centroidTree%
  "67219349 67215195 67217307 67218629 s 67217891 a s a 67221325 67220665 s 67219557 a 67219747 67217517 a s 67217507 67215441 a 106401 104127 a s a s"
private theorem band78LowPart379_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart379 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart373 : Tree := .split .a band78LowPart374 band78LowPart379
private theorem band78LowPart373_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart373 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart374_ok,band78LowPart379_ok⟩

private def band78LowPart382 : Tree := centroidTree%
  "1 117659 117079 a r 1 117379 116789 a r s 1 117099 116497 a r 117093 s s 116819 s 1 116497 115911 a r 116467 s 116169 s 115573 s"
  "a 115603 114427 a 114959 113733 a s 114313 1 a 114267 s s a 113241 1 a 113095 s 112375 s 111449 a a 109047 106615 a 0 0 a s"
  "0 a a"
private theorem band78LowPart382_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart382 ⟨⟨7/8,7/4⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart383 : Tree := centroidTree%
  "117659 117079 a 117379 116789 a s 117099 116497 a 117093 s s 116819 s 116497 115911 a 116467 s 116169 s 115573 s a 115603 114427 a 114959 113733 a s"
  "114313 113041 a 114267 s s a 113241 112045 a 113095 s 112375 s 111449 a a 109047 106615 a 107211 104577 a s 67214329 103331 s a a 134329981 r"
private theorem band78LowPart383_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart383 ⟨⟨7/8,7/4⟩,⟨1/2,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart381 : Tree := .split .r band78LowPart382 band78LowPart383
private theorem band78LowPart381_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart381 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart382_ok,band78LowPart383_ok⟩

private def band78LowPart384 : Tree := centroidTree%
  "116287 113643 a 0 0 a s 0 0 a 0 s a 134336693 r 106759 103541 100501 a s 101197 0 s a a"
private theorem band78LowPart384_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart384 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart380 : Tree := .split .s band78LowPart381 band78LowPart384
private theorem band78LowPart380_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart380 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart381_ok,band78LowPart384_ok⟩

private def band78LowPart372 : Tree := .split .s band78LowPart373 band78LowPart380
private theorem band78LowPart372_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart372 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart373_ok,band78LowPart380_ok⟩

private def band78LowPart2 : Tree := .split .a band78LowPart3 band78LowPart372
private theorem band78LowPart2_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart3_ok,band78LowPart372_ok⟩

private def band78LowPart0 : Tree := .split .s band78LowPart1 band78LowPart2
private theorem band78LowPart0_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart1_ok,band78LowPart2_ok⟩

private def band78LowPart386 : Tree := centroidTree%
  "67210737 67188041 67200619 67205909 67209399 67207883 a s 67205909 67206367 67204845 a s a s 67200619 67205909 67203323 67201797 a s 67203329 67203101 s 67203329 67201681 s a 67201353 s a s"
  "a s a"
private theorem band78LowPart386_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart386 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart387 : Tree := centroidTree%
  "67215195 67216015 67214127 a s 67215195 67213613 a 67212229 67210321 a s a 67213357 67211259 a 67211993 s 67210403 a s 67211909 67210199 a 67209591 s 67208483 67206761 a 67205789 s a"
  "67206219 67201995 a s a 0 0 a 100589 95631 a 134316131 s 90611 85541 a 0 s a r s 67206177 67201957 s 67202749 a 67197735 84587 a s 67199301 67195841"
  "a 67191921 s a 0 0 a s a"
private theorem band78LowPart387_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart387 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def band78LowPart385 : Tree := .split .s band78LowPart386 band78LowPart387
private theorem band78LowPart385_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowPart385 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart386_ok,band78LowPart387_ok⟩

def band78LowTree : Tree := .split .a band78LowPart0 band78LowPart385
private theorem band78LowTree_ok : accepts sharedFloor WideLog.register (1/4) band78Low band78LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨band78LowPart0_ok,band78LowPart385_ok⟩

theorem band78Low_checked : check sharedFloor WideLog.register (1/4) band78Low band78LowTree band78Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,band78LowTree_ok⟩

def band78Atlas : Atlas := .split 2 band78High band78HighTree (.low band78Low band78LowTree)

theorem band78_valid : band78Atlas.ValidWith (check sharedFloor WideLog.register) band78Range 1 := by
  exact ⟨by decide +kernel,by decide +kernel,band78High_checked,by decide +kernel,band78Low_checked⟩

end Borcea.FiniteExclusions.CriticalCover
