import Borcea.SeventeenMeshPhysical
import Borcea.SeventeenFineOffsets

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover FiniteCells

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def mesh96to99Domain : Cell := ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

def mesh96to99Low : Band := ⟨95,98,2228/1000,4561/1000⟩

private def mesh96to99LowPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh96to99LowPart1_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh96to99LowPart4_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart7 : Tree := centroidTree%
  "62434"
private theorem mesh96to99LowPart7_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart9 : Tree := centroidTree%
  "J"
private theorem mesh96to99LowPart9_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart12 : Tree := centroidTree%
  "J J J J 3 J 6593509606 a s s a a s"
private theorem mesh96to99LowPart12_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart15 : Tree := centroidTree%
  "62837 3 63037 6627063552 6694172416 a s a s"
private theorem mesh96to99LowPart15_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart15 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart17 : Tree := centroidTree%
  "62837 62636 62737 62837 62806 a s 62737 62679 a 62736 62666 a s a s a"
private theorem mesh96to99LowPart17_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart17 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart20 : Tree := centroidTree%
  "62937 63037 6744503865 a s 62937 62980 62946 a 62975 62940 a s 33615898 r s 62887 62917 62882 a s 33616065 r 62911 62877 a 62905 62871 a s 33615898 r"
  "s a a"
private theorem mesh96to99LowPart20_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart20 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart22 : Tree := centroidTree%
  "6727726728 6744503933 6761281144 s 33615562 r s 6744503866 63004 a 63033 62998 a s 33615730 r 63027 62993 a 63022 62987 a s 33615562 r s a"
private theorem mesh96to99LowPart22_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart22 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart23 : Tree := centroidTree%
  "62969 62935 a 62964 62929 a s 33615730 r 62958 62923 a 62952 62918 a s 33615562 r s 62900 62865 a 62904 s 33615730 r 62898 s a"
private theorem mesh96to99LowPart23_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart23 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart21 : Tree := .split .a mesh96to99LowPart22 mesh96to99LowPart23
private theorem mesh96to99LowPart21_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart21 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart22_ok,mesh96to99LowPart23_ok⟩

private def mesh96to99LowPart19 : Tree := .split .s mesh96to99LowPart20 mesh96to99LowPart21
private theorem mesh96to99LowPart19_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart19 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart20_ok,mesh96to99LowPart21_ok⟩

private def mesh96to99LowPart24 : Tree := centroidTree%
  "62853 62819 a 62848 62813 a s 33616065 r 62852 s 62840 s 62794 a 62724 62654 a 62712 62641 a s 62699 62628 a 62687 62616 a s s a"
private theorem mesh96to99LowPart24_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart24 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart18 : Tree := .split .a mesh96to99LowPart19 mesh96to99LowPart24
private theorem mesh96to99LowPart18_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart18 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart19_ok,mesh96to99LowPart24_ok⟩

private def mesh96to99LowPart16 : Tree := .split .s mesh96to99LowPart17 mesh96to99LowPart18
private theorem mesh96to99LowPart16_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart16 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart17_ok,mesh96to99LowPart18_ok⟩

private def mesh96to99LowPart14 : Tree := .split .a mesh96to99LowPart15 mesh96to99LowPart16
private theorem mesh96to99LowPart14_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart15_ok,mesh96to99LowPart16_ok⟩

private def mesh96to99LowPart28 : Tree := centroidTree%
  "6593509318 6576732293 6643841027 a s"
private theorem mesh96to99LowPart28_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart28 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart30 : Tree := centroidTree%
  "6660618130 6677395195 6744503991 a 6710949617 6761281197 6761281182 63104 a s 33615224 r a s a"
private theorem mesh96to99LowPart30_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart30 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart31 : Tree := centroidTree%
  "6694172543 6677395301 6727726881 a s 6744504039 6761281250 s 33615054 r 6744504020 63157 a 63187 63152 a s 33614884 r s 63133 63099 a 63128 63093 a s 33615054 r 63123 63088 a"
  "63118 63083 a s 33614884 r s a a"
private theorem mesh96to99LowPart31_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart31 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart29 : Tree := .split .s mesh96to99LowPart30 mesh96to99LowPart31
private theorem mesh96to99LowPart29_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart29 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart30_ok,mesh96to99LowPart31_ok⟩

private def mesh96to99LowPart27 : Tree := .split .a mesh96to99LowPart28 mesh96to99LowPart29
private theorem mesh96to99LowPart27_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart27 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart28_ok,mesh96to99LowPart29_ok⟩

private def mesh96to99LowPart33 : Tree := centroidTree%
  "6610286709 6694172658 a 6660618340 6677395408 6727726988 a 6710949831 6744504195 6744504182 6778058580 a s 33614198 r a s a s"
private theorem mesh96to99LowPart33_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart33 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart36 : Tree := centroidTree%
  "6710949723 6744504146 s 6744504078 6778058501 63236 s 33614542 r s 6778058476 63206 s a a"
private theorem mesh96to99LowPart36_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart36 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart37 : Tree := centroidTree%
  "63182 63147 a 63177 63142 a s 33614713 r 63172 63137 a 63167 63132 a s 33614542 r s 63113 63078 a 63107 63073 a s 33614713 r 63102 63067 a 63107"
  "s 33614542 r s a"
private theorem mesh96to99LowPart37_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart37 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart35 : Tree := .split .a mesh96to99LowPart36 mesh96to99LowPart37
private theorem mesh96to99LowPart35_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart35 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart36_ok,mesh96to99LowPart37_ok⟩

private def mesh96to99LowPart39 : Tree := centroidTree%
  "6761281344 63290 33614198 r s 6778058525 63261 s 33614370 r 63256 s a 63231 63196 a 63226 63192 a s 33614370 r 63221 63187 a 63216 63182 a s 33614198 r s"
  "a"
private theorem mesh96to99LowPart39_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart39 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart40 : Tree := centroidTree%
  "63162 63127 a 63157 63122 a s 33614370 r 63161 33614198 r s 63102 a"
private theorem mesh96to99LowPart40_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart40 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart38 : Tree := .split .a mesh96to99LowPart39 mesh96to99LowPart40
private theorem mesh96to99LowPart38_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart38 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart39_ok,mesh96to99LowPart40_ok⟩

private def mesh96to99LowPart34 : Tree := .split .s mesh96to99LowPart35 mesh96to99LowPart38
private theorem mesh96to99LowPart34_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart34 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart35_ok,mesh96to99LowPart38_ok⟩

private def mesh96to99LowPart32 : Tree := .split .a mesh96to99LowPart33 mesh96to99LowPart34
private theorem mesh96to99LowPart32_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart32 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart33_ok,mesh96to99LowPart34_ok⟩

private def mesh96to99LowPart26 : Tree := .split .s mesh96to99LowPart27 mesh96to99LowPart32
private theorem mesh96to99LowPart26_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart26 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart27_ok,mesh96to99LowPart32_ok⟩

private def mesh96to99LowPart44 : Tree := centroidTree%
  "6778058345 63075 s 63064 s 63051 a 63016 62982 a 63011 62976 a s 33615393 r 63005 62971 a 63000 62965 a s 33615224 r s 63004 s a"
private theorem mesh96to99LowPart44_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart44 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart45 : Tree := centroidTree%
  "62957 62887 a 62945 62875 a s 62934 62864 a 62923 62852 a s s"
private theorem mesh96to99LowPart45_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart45 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart43 : Tree := .split .a mesh96to99LowPart44 mesh96to99LowPart45
private theorem mesh96to99LowPart43_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart43 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart44_ok,mesh96to99LowPart45_ok⟩

private def mesh96to99LowPart46 : Tree := centroidTree%
  "62817 62746 a 62805 62734 a s 62793 62722 a 62802 s s 62696 a"
private theorem mesh96to99LowPart46_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart46 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart42 : Tree := .split .a mesh96to99LowPart43 mesh96to99LowPart46
private theorem mesh96to99LowPart42_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart42 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart43_ok,mesh96to99LowPart46_ok⟩

private def mesh96to99LowPart47 : Tree := centroidTree%
  "63053 62983 a 63042 62972 a s 63031 62961 a 63021 62950 a s s 62912 62841 a 62901 62830 a s 62890 62818 a 62899 s s a 62790 62646 a"
  "62767 62622 a s a"
private theorem mesh96to99LowPart47_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart47 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart41 : Tree := .split .s mesh96to99LowPart42 mesh96to99LowPart47
private theorem mesh96to99LowPart41_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart41 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart42_ok,mesh96to99LowPart47_ok⟩

private def mesh96to99LowPart25 : Tree := .split .a mesh96to99LowPart26 mesh96to99LowPart41
private theorem mesh96to99LowPart25_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart25 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart26_ok,mesh96to99LowPart41_ok⟩

private def mesh96to99LowPart13 : Tree := .split .s mesh96to99LowPart14 mesh96to99LowPart25
private theorem mesh96to99LowPart13_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart14_ok,mesh96to99LowPart25_ok⟩

private def mesh96to99LowPart11 : Tree := .split .a mesh96to99LowPart12 mesh96to99LowPart13
private theorem mesh96to99LowPart11_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart12_ok,mesh96to99LowPart13_ok⟩

private def mesh96to99LowPart51 : Tree := centroidTree%
  "J"
private theorem mesh96to99LowPart51_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart51 ⟨⟨7/32,35/128⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart53 : Tree := centroidTree%
  "J J 6576732614 a s 6610286934 6643841238 6660618439 6694172864 s s a a"
private theorem mesh96to99LowPart53_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart53 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart55 : Tree := centroidTree%
  "J 6610287033 a 6593509929 6643841452 a s"
private theorem mesh96to99LowPart55_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart55 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart57 : Tree := centroidTree%
  "6660618554 6677395624 6727727206 a 6710950049 6744504414 6744504402 6778058800 a s 33613155 r a s a"
private theorem mesh96to99LowPart57_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart57 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart59 : Tree := centroidTree%
  "6694172972 6677395734 6727727316 a s"
private theorem mesh96to99LowPart59_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart59 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart61 : Tree := centroidTree%
  "6744504473 6761281614 6778058826 63560 63543 a s 6794836042 r s 33612979 r 6778058796 63530 63513 a s 6794836012 r 63528 63511 a 63526 63509 a s 6828390440 r s 33612979 r a"
  "a"
private theorem mesh96to99LowPart61_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart61 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart63 : Tree := centroidTree%
  "6744504457 6778058856 a 6761281669 63588 63571 a 63586 63569 a s 6794836068 r a s 33612803 r"
private theorem mesh96to99LowPart63_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart63 ⟨⟨161/512,329/1024⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart64 : Tree := centroidTree%
  "63558 63541 a 63556 63539 a s 6811613254 r 63554 63537 a 63552 63535 a s 6845167682 r s 63524 63507 a 63522 63505 a s 6861944868 r 63524 6895499296 r s"
  "a 33612803 r"
private theorem mesh96to99LowPart64_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart64 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart62 : Tree := .split .a mesh96to99LowPart63 mesh96to99LowPart64
private theorem mesh96to99LowPart62_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart62 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart63_ok,mesh96to99LowPart64_ok⟩

private def mesh96to99LowPart60 : Tree := .split .s mesh96to99LowPart61 mesh96to99LowPart62
private theorem mesh96to99LowPart60_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart60 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart61_ok,mesh96to99LowPart62_ok⟩

private def mesh96to99LowPart58 : Tree := .split .a mesh96to99LowPart59 mesh96to99LowPart60
private theorem mesh96to99LowPart58_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart58 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart59_ok,mesh96to99LowPart60_ok⟩

private def mesh96to99LowPart56 : Tree := .split .s mesh96to99LowPart57 mesh96to99LowPart58
private theorem mesh96to99LowPart56_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart56 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart57_ok,mesh96to99LowPart58_ok⟩

private def mesh96to99LowPart54 : Tree := .split .a mesh96to99LowPart55 mesh96to99LowPart56
private theorem mesh96to99LowPart54_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart54 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart55_ok,mesh96to99LowPart56_ok⟩

private def mesh96to99LowPart52 : Tree := .split .s mesh96to99LowPart53 mesh96to99LowPart54
private theorem mesh96to99LowPart52_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart52 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart53_ok,mesh96to99LowPart54_ok⟩

private def mesh96to99LowPart50 : Tree := .split .a mesh96to99LowPart51 mesh96to99LowPart52
private theorem mesh96to99LowPart50_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart50 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart51_ok,mesh96to99LowPart52_ok⟩

private def mesh96to99LowPart66 : Tree := centroidTree%
  "457314 719272 1046972 6661601738 6695156179 850229 1046887 a s s s a a"
private theorem mesh96to99LowPart66_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart66 ⟨⟨7/32,35/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart69 : Tree := centroidTree%
  "6627064349 6643841553 6677395979 s s 6677395871 6660618634 6694173001 a s 6727727491 6744504642 F r 6727727412 6761281811 a 6761281840 6778059019 6778059003 F 6778059001 6794836216 s r s a 6794836239 r a s F"
  "r s a s a"
private theorem mesh96to99LowPart69_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart69 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart73 : Tree := centroidTree%
  "6710950159 6744504517 6761281699 6778058911 s 33612626 r a a"
private theorem mesh96to99LowPart73_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart73 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart74 : Tree := centroidTree%
  "6727727367 6727727356 6761281755 a s F r 6778058941 6778058904 63627 a 63642 63625 a s a 6761281717 6778058917 a 6778058932 63655 a s 63640 63623 a 63638 63621 a s a s"
  "6828390597 r 33612449 r a"
private theorem mesh96to99LowPart74_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart74 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart72 : Tree := .split .s mesh96to99LowPart73 mesh96to99LowPart74
private theorem mesh96to99LowPart72_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart72 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart73_ok,mesh96to99LowPart74_ok⟩

private def mesh96to99LowPart78 : Tree := centroidTree%
  "6778058882 63616 63599 a s 63614 63597 a 63612 63595 a s s 63584 63567 a 63582 63565 a s 63580 63563 a 63578 63561 a s s a 63550 63533 a"
  "63548 63531 a s 63550 s 63520 a a"
private theorem mesh96to99LowPart78_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart78 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart79 : Tree := centroidTree%
  "63610 63593 a 63608 63591 a s 63606 63589 a 63604 63587 a s s 63576 63559 a 63574 63557 a s 63576 s a 63546 63512 a 63542 63507 a s"
  "a"
private theorem mesh96to99LowPart79_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart79 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart77 : Tree := .split .s mesh96to99LowPart78 mesh96to99LowPart79
private theorem mesh96to99LowPart77_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart77 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart78_ok,mesh96to99LowPart79_ok⟩

private def mesh96to99LowPart80 : Tree := centroidTree%
  "7063271577"
private theorem mesh96to99LowPart80_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart80 ⟨⟨161/512,21/64⟩,⟨1/4,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart76 : Tree := .split .r mesh96to99LowPart77 mesh96to99LowPart80
private theorem mesh96to99LowPart76_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart76 ⟨⟨161/512,21/64⟩,⟨0,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart77_ok,mesh96to99LowPart80_ok⟩

private def mesh96to99LowPart81 : Tree := centroidTree%
  "33612626"
private theorem mesh96to99LowPart81_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart81 ⟨⟨161/512,21/64⟩,⟨1/2,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart75 : Tree := .split .r mesh96to99LowPart76 mesh96to99LowPart81
private theorem mesh96to99LowPart75_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart75 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart76_ok,mesh96to99LowPart81_ok⟩

private def mesh96to99LowPart71 : Tree := .split .a mesh96to99LowPart72 mesh96to99LowPart75
private theorem mesh96to99LowPart71_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart71 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart72_ok,mesh96to99LowPart75_ok⟩

private def mesh96to99LowPart87 : Tree := centroidTree%
  "6744504569 6761281781 6778058995 s s 6778058963 6778058960 F 63696 63687 a 63695 63687 a s r s s 6778058947 F 6794836159 63682 s r 63681 s s a a"
private theorem mesh96to99LowPart87_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart87 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart88 : Tree := centroidTree%
  "F 6778058930 63669 s r 63668 s 63666 s 63653 a 63636 63619 a 63634 63617 a s 63632 63615 a 63630 63613 a s s a"
private theorem mesh96to99LowPart88_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart88 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart86 : Tree := .split .a mesh96to99LowPart87 mesh96to99LowPart88
private theorem mesh96to99LowPart86_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart86 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart87_ok,mesh96to99LowPart88_ok⟩

private def mesh96to99LowPart91 : Tree := centroidTree%
  "6778058990 F 6778058973 63710 63702 a s r F 63709 63701 a 63708 63700 a s r s a F 63694 63686 a 63695 s r 63694 s 63679 a a"
private theorem mesh96to99LowPart91_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart91 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart92 : Tree := centroidTree%
  "F 63724 63716 a 63723 63715 a s r F 63722 63714 a 63721 63713 a s r s F 63707 63699 a 63708 s r 63707 s a 63692 63675 a"
  "63690 63674 a s a"
private theorem mesh96to99LowPart92_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart92 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart90 : Tree := .split .s mesh96to99LowPart91 mesh96to99LowPart92
private theorem mesh96to99LowPart90_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart90 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart91_ok,mesh96to99LowPart92_ok⟩

private def mesh96to99LowPart93 : Tree := centroidTree%
  "63662 63645 a 63660 63643 a s 63659 63642 a 63657 63640 a s s 63628 63611 a 63626 63609 a s 63625 63608 a 63627 s s a"
private theorem mesh96to99LowPart93_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart93 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart89 : Tree := .split .a mesh96to99LowPart90 mesh96to99LowPart93
private theorem mesh96to99LowPart89_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart89 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart90_ok,mesh96to99LowPart93_ok⟩

private def mesh96to99LowPart85 : Tree := .split .s mesh96to99LowPart86 mesh96to99LowPart89
private theorem mesh96to99LowPart85_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart85 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart86_ok,mesh96to99LowPart89_ok⟩

private def mesh96to99LowPart94 : Tree := centroidTree%
  "6979385615"
private theorem mesh96to99LowPart94_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart94 ⟨⟨77/256,161/512⟩,⟨1/4,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart84 : Tree := .split .r mesh96to99LowPart85 mesh96to99LowPart94
private theorem mesh96to99LowPart84_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart84 ⟨⟨77/256,161/512⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart85_ok,mesh96to99LowPart94_ok⟩

private def mesh96to99LowPart95 : Tree := centroidTree%
  "63602 63585 a 63600 63583 a s 6929053810 r 63602 6962608238 r s 63598 7012939882 r 63594 s s 63572 63568 s 63564 s a 63538 63503 a 63534 63499 a s"
  "63530 63495 a 63526 63491 a s s a"
private theorem mesh96to99LowPart95_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart95 ⟨⟨161/512,21/64⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart83 : Tree := .split .a mesh96to99LowPart84 mesh96to99LowPart95
private theorem mesh96to99LowPart83_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart83 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart84_ok,mesh96to99LowPart95_ok⟩

private def mesh96to99LowPart96 : Tree := centroidTree%
  "33612271"
private theorem mesh96to99LowPart96_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart96 ⟨⟨77/256,21/64⟩,⟨1/2,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart82 : Tree := .split .r mesh96to99LowPart83 mesh96to99LowPart96
private theorem mesh96to99LowPart82_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart82 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart83_ok,mesh96to99LowPart96_ok⟩

private def mesh96to99LowPart70 : Tree := .split .s mesh96to99LowPart71 mesh96to99LowPart82
private theorem mesh96to99LowPart70_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart70 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart71_ok,mesh96to99LowPart82_ok⟩

private def mesh96to99LowPart68 : Tree := .split .a mesh96to99LowPart69 mesh96to99LowPart70
private theorem mesh96to99LowPart68_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart68 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart69_ok,mesh96to99LowPart70_ok⟩

private def mesh96to99LowPart102 : Tree := centroidTree%
  "6695418293 6710950327 6727727537 6727727526 6744504710 a s s a"
private theorem mesh96to99LowPart102_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart102 ⟨⟨35/128,147/512⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart105 : Tree := centroidTree%
  "6744504694 6744504683 6761281866 a s"
private theorem mesh96to99LowPart105_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart105 ⟨⟨147/512,301/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart107 : Tree := centroidTree%
  "6761281837 6761281831 6778059031 a s F 6778059016 63753 63745 a s r F 63752 63744 a 63751 63743 a s r s F 63737 63729 a 63736 63728 a s r F"
  "63735 63727 a 63734 63726 a s r s a a"
private theorem mesh96to99LowPart107_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart107 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart109 : Tree := centroidTree%
  "6778059046 F 6778059044 6778059041 63773 a s r s F 63767 63759 a 63766 63758 a s r F 63765 63757 a 63764 63756 a s r s a"
private theorem mesh96to99LowPart109_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart109 ⟨⟨301/1024,609/2048⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart110 : Tree := centroidTree%
  "F 63750 63742 a 63749 63741 a s r F 63749 63740 a 63748 63739 a s r s F 63734 63725 a 63733 63724 a s r 63734 s a"
private theorem mesh96to99LowPart110_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart110 ⟨⟨609/2048,77/256⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart108 : Tree := .split .a mesh96to99LowPart109 mesh96to99LowPart110
private theorem mesh96to99LowPart108_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart108 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart109_ok,mesh96to99LowPart110_ok⟩

private def mesh96to99LowPart106 : Tree := .split .s mesh96to99LowPart107 mesh96to99LowPart108
private theorem mesh96to99LowPart106_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart106 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart107_ok,mesh96to99LowPart108_ok⟩

private def mesh96to99LowPart104 : Tree := .split .a mesh96to99LowPart105 mesh96to99LowPart106
private theorem mesh96to99LowPart104_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart104 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart105_ok,mesh96to99LowPart106_ok⟩

private def mesh96to99LowPart113 : Tree := centroidTree%
  "F"
private theorem mesh96to99LowPart113_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart113 ⟨⟨147/512,301/1024⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart116 : Tree := centroidTree%
  "6761281896 6778059075 6778059059 a 6778059074 63795 63787 a 63794 63786 a s a s a"
private theorem mesh96to99LowPart116_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart116 ⟨⟨147/512,301/1024⟩,⟨1/8,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart117 : Tree := centroidTree%
  "F 6761281889 6778059089 a 6761281887 6778059087 6778059084 6794836292 a s a s 6778059070 6794836278 a 6778059069 63801 a s 63793 63785 a 63793 63784 a s a 63808 63800 a 63808 63799"
  "a s 63792 63783 a F s a s a r"
private theorem mesh96to99LowPart117_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart117 ⟨⟨147/512,301/1024⟩,⟨1/8,3/16⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart115 : Tree := .split .s mesh96to99LowPart116 mesh96to99LowPart117
private theorem mesh96to99LowPart115_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart115 ⟨⟨147/512,301/1024⟩,⟨1/8,3/16⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart116_ok,mesh96to99LowPart117_ok⟩

private def mesh96to99LowPart118 : Tree := centroidTree%
  "6828390767"
private theorem mesh96to99LowPart118_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart118 ⟨⟨147/512,301/1024⟩,⟨3/16,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart114 : Tree := .split .r mesh96to99LowPart115 mesh96to99LowPart118
private theorem mesh96to99LowPart114_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart114 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart115_ok,mesh96to99LowPart118_ok⟩

private def mesh96to99LowPart112 : Tree := .split .r mesh96to99LowPart113 mesh96to99LowPart114
private theorem mesh96to99LowPart112_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart112 ⟨⟨147/512,301/1024⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart113_ok,mesh96to99LowPart114_ok⟩

private def mesh96to99LowPart120 : Tree := centroidTree%
  "F"
private theorem mesh96to99LowPart120_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart120 ⟨⟨301/1024,77/256⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart123 : Tree := centroidTree%
  "63780 63772 a 63779 63771 a s 63779 63770 a 63778 63769 a s s 63764 63755 a 63763 63754 a s 63762 63753 a 63761 63753 a s s a 63747"
  "63738 a 63748 s 63747 s 63732 a a"
private theorem mesh96to99LowPart123_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart123 ⟨⟨301/1024,77/256⟩,⟨1/8,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart124 : Tree := centroidTree%
  "63777 63768 a 63776 63768 a s 63775 63767 a F s s 63760 63752 a 63761 s F s a 63745 63728 a F s a"
private theorem mesh96to99LowPart124_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart124 ⟨⟨301/1024,77/256⟩,⟨1/8,3/16⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart122 : Tree := .split .s mesh96to99LowPart123 mesh96to99LowPart124
private theorem mesh96to99LowPart122_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart122 ⟨⟨301/1024,77/256⟩,⟨1/8,3/16⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart123_ok,mesh96to99LowPart124_ok⟩

private def mesh96to99LowPart125 : Tree := centroidTree%
  "6912276781"
private theorem mesh96to99LowPart125_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart125 ⟨⟨301/1024,77/256⟩,⟨3/16,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart121 : Tree := .split .r mesh96to99LowPart122 mesh96to99LowPart125
private theorem mesh96to99LowPart121_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart121 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart122_ok,mesh96to99LowPart125_ok⟩

private def mesh96to99LowPart119 : Tree := .split .r mesh96to99LowPart120 mesh96to99LowPart121
private theorem mesh96to99LowPart119_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart119 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart120_ok,mesh96to99LowPart121_ok⟩

private def mesh96to99LowPart111 : Tree := .split .a mesh96to99LowPart112 mesh96to99LowPart119
private theorem mesh96to99LowPart111_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart111 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart112_ok,mesh96to99LowPart119_ok⟩

private def mesh96to99LowPart103 : Tree := .split .s mesh96to99LowPart104 mesh96to99LowPart111
private theorem mesh96to99LowPart103_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart103 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart104_ok,mesh96to99LowPart111_ok⟩

private def mesh96to99LowPart101 : Tree := .split .a mesh96to99LowPart102 mesh96to99LowPart103
private theorem mesh96to99LowPart101_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart101 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart102_ok,mesh96to99LowPart103_ok⟩

private def mesh96to99LowPart128 : Tree := centroidTree%
  "6745749951 1243530 1309065 a 1243535 1309070 a s s"
private theorem mesh96to99LowPart128_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart128 ⟨⟨35/128,287/1024⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart130 : Tree := centroidTree%
  "F"
private theorem mesh96to99LowPart130_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart130 ⟨⟨287/1024,147/512⟩,⟨0,1/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart133 : Tree := centroidTree%
  "6744504739 6761281922 6761281917 6778059117 a s a"
private theorem mesh96to99LowPart133_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart133 ⟨⟨287/1024,147/512⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart134 : Tree := centroidTree%
  "6761281952 6761281947 6778059146 a s 6778059131 6778059115 6794836328 6794836320 a s a 6778059130 6778059127 F 6794836335 r a s F 6794836327 r F 6794836319 r a F 6794836327 r F 6794836318 r"
  "a s a s a"
private theorem mesh96to99LowPart134_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart134 ⟨⟨287/1024,147/512⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart132 : Tree := .split .s mesh96to99LowPart133 mesh96to99LowPart134
private theorem mesh96to99LowPart132_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart132 ⟨⟨287/1024,147/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart133_ok,mesh96to99LowPart134_ok⟩

private def mesh96to99LowPart137 : Tree := centroidTree%
  "6761281945 6778059145 a 6778059159 6778059141 F 6794836349 r a F 6794836356 r F 6794836348 r a s a s"
private theorem mesh96to99LowPart137_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart137 ⟨⟨287/1024,581/2048⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart139 : Tree := centroidTree%
  "6794836342 F 6794836334 r a F 6794836342 r F 6811613549 r a s F 6811613542 r F 6811613534 r a F 6811613541 r F 6811613533 r a s a"
private theorem mesh96to99LowPart139_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart139 ⟨⟨581/2048,147/512⟩,⟨1/8,1/4⟩,⟨255/256,1021/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart140 : Tree := centroidTree%
  "F 6794836341 r F 6811613548 r a F 6811613556 r F 6811613548 r a s F 6828390756 r F 6828390748 r a F 6828390755 r F 6828390747 r a s a"
private theorem mesh96to99LowPart140_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart140 ⟨⟨581/2048,147/512⟩,⟨1/8,1/4⟩,⟨1021/1024,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart138 : Tree := .split .s mesh96to99LowPart139 mesh96to99LowPart140
private theorem mesh96to99LowPart138_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart138 ⟨⟨581/2048,147/512⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart139_ok,mesh96to99LowPart140_ok⟩

private def mesh96to99LowPart136 : Tree := .split .a mesh96to99LowPart137 mesh96to99LowPart138
private theorem mesh96to99LowPart136_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart136 ⟨⟨287/1024,147/512⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart137_ok,mesh96to99LowPart138_ok⟩

private def mesh96to99LowPart142 : Tree := centroidTree%
  "6778059158 1374594 F 6794836363 r a s F 6794836356 r F 6811613563 r a F 6794836355 r F 6811613563 r a s a 1374595 F 6794836362 r a F s F 6811613570"
  "r F 6811613562 r a F s a s"
private theorem mesh96to99LowPart142_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart142 ⟨⟨287/1024,581/2048⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart143 : Tree := centroidTree%
  "F 6811613555 r F 6828390763 r a F 6828390770 r F 6828390762 r a s F 6845167970 r F 6845167962 r a F 6845167970 r 63837 a s a F 6828390769 r"
  "6845167977 a F s 6845167969 F a F s a s"
private theorem mesh96to99LowPart143_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart143 ⟨⟨581/2048,147/512⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart141 : Tree := .split .a mesh96to99LowPart142 mesh96to99LowPart143
private theorem mesh96to99LowPart141_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart141 ⟨⟨287/1024,147/512⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart142_ok,mesh96to99LowPart143_ok⟩

private def mesh96to99LowPart135 : Tree := .split .s mesh96to99LowPart136 mesh96to99LowPart141
private theorem mesh96to99LowPart135_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart135 ⟨⟨287/1024,147/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart136_ok,mesh96to99LowPart141_ok⟩

private def mesh96to99LowPart131 : Tree := .split .s mesh96to99LowPart132 mesh96to99LowPart135
private theorem mesh96to99LowPart131_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart131 ⟨⟨287/1024,147/512⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart132_ok,mesh96to99LowPart135_ok⟩

private def mesh96to99LowPart129 : Tree := .split .r mesh96to99LowPart130 mesh96to99LowPart131
private theorem mesh96to99LowPart129_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart129 ⟨⟨287/1024,147/512⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart130_ok,mesh96to99LowPart131_ok⟩

private def mesh96to99LowPart127 : Tree := .split .a mesh96to99LowPart128 mesh96to99LowPart129
private theorem mesh96to99LowPart127_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart127 ⟨⟨35/128,147/512⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart128_ok,mesh96to99LowPart129_ok⟩

private def mesh96to99LowPart145 : Tree := centroidTree%
  "F"
private theorem mesh96to99LowPart145_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart145 ⟨⟨147/512,77/256⟩,⟨0,1/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart150 : Tree := centroidTree%
  "6778059102 6778059083 F 6794836291 r a 6794836298 F 6794836290 r a s a 6778059098 6794836306 a 6778059097 F 6794836305 r a s F 6794836298 r F 6811613505 r a F 6811613513 r"
  "63812 a s a s"
private theorem mesh96to99LowPart150_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart150 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart151 : Tree := centroidTree%
  "F 6811613499 r 63798 a 63806 63797 a s 63790 63782 a 63789 63781 a s a 63805 63797 a 63804 63796 a s 63788 63780 a 63787 63779 a s a"
  "s"
private theorem mesh96to99LowPart151_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart151 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart149 : Tree := .split .a mesh96to99LowPart150 mesh96to99LowPart151
private theorem mesh96to99LowPart149_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart149 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart150_ok,mesh96to99LowPart151_ok⟩

private def mesh96to99LowPart154 : Tree := centroidTree%
  "6794836313 F 6794836304 r a F 6794836312 r F 6811613519 r a s F 6811613512 r 63812 a 63819 63811 a s a"
private theorem mesh96to99LowPart154_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart154 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart155 : Tree := centroidTree%
  "F 6811613527 r F 6811613519 r a F 6811613526 r F 6828390734 r a s 63818 63810 a 63817 63809 a s a"
private theorem mesh96to99LowPart155_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart155 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart153 : Tree := .split .s mesh96to99LowPart154 mesh96to99LowPart155
private theorem mesh96to99LowPart153_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart153 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart154_ok,mesh96to99LowPart155_ok⟩

private def mesh96to99LowPart156 : Tree := centroidTree%
  "63803 63795 a 63802 63794 a s 63787 63778 a 63786 63777 a s a 63802 63793 a 63801 63792 a s 63785 63776 a 63784 63776 a s a s"
private theorem mesh96to99LowPart156_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart156 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart152 : Tree := .split .a mesh96to99LowPart153 mesh96to99LowPart156
private theorem mesh96to99LowPart152_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart152 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart153_ok,mesh96to99LowPart156_ok⟩

private def mesh96to99LowPart148 : Tree := .split .s mesh96to99LowPart149 mesh96to99LowPart152
private theorem mesh96to99LowPart148_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart148 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart149_ok,mesh96to99LowPart152_ok⟩

private def mesh96to99LowPart157 : Tree := centroidTree%
  "63773 63765 a 63772 63764 a s 63758 a 63772 63763 a 63771 63762 a s 63757 a s 63742 63725 a 63740 63723 a s a 63772 63755 a 63770 63753"
  "a s 63738 63721 a 63736 63719 a s a s"
private theorem mesh96to99LowPart157_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart157 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart147 : Tree := .split .a mesh96to99LowPart148 mesh96to99LowPart157
private theorem mesh96to99LowPart147_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart147 ⟨⟨147/512,77/256⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart148_ok,mesh96to99LowPart157_ok⟩

private def mesh96to99LowPart161 : Tree := centroidTree%
  "F 6811613525 r 63825 a F 6828390740 r 63824 a s 63817 63808 a 63816 63807 a s a F 6828390740 r 63823 a 63831 63822 a s 63815 63807 a 63814"
  "63806 a s a s"
private theorem mesh96to99LowPart161_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart161 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart162 : Tree := centroidTree%
  "63800 63791 a 63799 63791 a s 63783 63775 a 63784 s a 63798 63790 a 63797 63789 a s 63783 a s"
private theorem mesh96to99LowPart162_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart162 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart160 : Tree := .split .a mesh96to99LowPart161 mesh96to99LowPart162
private theorem mesh96to99LowPart160_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart160 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart161_ok,mesh96to99LowPart162_ok⟩

private def mesh96to99LowPart163 : Tree := centroidTree%
  "63830 63822 a 63829 63821 a s 63813 63805 a 63812 63804 a s a F s 63796 63788 a 63797 s 63782 a F s a"
private theorem mesh96to99LowPart163_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart163 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart159 : Tree := .split .s mesh96to99LowPart160 mesh96to99LowPart163
private theorem mesh96to99LowPart159_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart159 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart160_ok,mesh96to99LowPart163_ok⟩

private def mesh96to99LowPart164 : Tree := centroidTree%
  "63768 63751 a 63766 63750 a s 63735 63718 a 63733 63716 a s a 63765 63748 a F s 63731 63714 a F s a s"
private theorem mesh96to99LowPart164_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart164 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart158 : Tree := .split .a mesh96to99LowPart159 mesh96to99LowPart164
private theorem mesh96to99LowPart158_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart158 ⟨⟨147/512,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart159_ok,mesh96to99LowPart164_ok⟩

private def mesh96to99LowPart146 : Tree := .split .s mesh96to99LowPart147 mesh96to99LowPart158
private theorem mesh96to99LowPart146_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart146 ⟨⟨147/512,77/256⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart147_ok,mesh96to99LowPart158_ok⟩

private def mesh96to99LowPart144 : Tree := .split .r mesh96to99LowPart145 mesh96to99LowPart146
private theorem mesh96to99LowPart144_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart144 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart145_ok,mesh96to99LowPart146_ok⟩

private def mesh96to99LowPart126 : Tree := .split .a mesh96to99LowPart127 mesh96to99LowPart144
private theorem mesh96to99LowPart126_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart126 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart127_ok,mesh96to99LowPart144_ok⟩

private def mesh96to99LowPart100 : Tree := .split .s mesh96to99LowPart101 mesh96to99LowPart126
private theorem mesh96to99LowPart100_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart100 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart101_ok,mesh96to99LowPart126_ok⟩

private def mesh96to99LowPart165 : Tree := centroidTree%
  "7096826399"
private theorem mesh96to99LowPart165_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart165 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart99 : Tree := .split .r mesh96to99LowPart100 mesh96to99LowPart165
private theorem mesh96to99LowPart99_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart99 ⟨⟨35/128,77/256⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart100_ok,mesh96to99LowPart165_ok⟩

private def mesh96to99LowPart166 : Tree := centroidTree%
  "F"
private theorem mesh96to99LowPart166_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart166 ⟨⟨35/128,77/256⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart98 : Tree := .split .r mesh96to99LowPart99 mesh96to99LowPart166
private theorem mesh96to99LowPart98_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart98 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart99_ok,mesh96to99LowPart166_ok⟩

private def mesh96to99LowPart173 : Tree := centroidTree%
  "F 63720 63712 a 63721 s r 63720 s 63719 s 63705 a 63689 63672 a 63687 63670 a s 63685 63668 a 63683 63666 a s s a"
private theorem mesh96to99LowPart173_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart173 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart174 : Tree := centroidTree%
  "63655 63638 a 63653 63636 a s 63651 63634 a 63653 s s 63625 a"
private theorem mesh96to99LowPart174_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart174 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart172 : Tree := .split .a mesh96to99LowPart173 mesh96to99LowPart174
private theorem mesh96to99LowPart172_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart172 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart173_ok,mesh96to99LowPart174_ok⟩

private def mesh96to99LowPart175 : Tree := centroidTree%
  "63715 63698 a 63713 63696 a s 63711 63695 a 63710 63693 a s s 63681 63664 a 63679 63662 a s 63678 63661 a 63676 63659 a s s a 63651"
  "63617 a 63648 63613 a s a"
private theorem mesh96to99LowPart175_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart175 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart171 : Tree := .split .s mesh96to99LowPart172 mesh96to99LowPart175
private theorem mesh96to99LowPart171_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart171 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart172_ok,mesh96to99LowPart175_ok⟩

private def mesh96to99LowPart176 : Tree := centroidTree%
  "63591 63556 a 63587 63552 a s 63583 63548 a 63579 63544 a s s 63522 63487 a 63518 63483 a s 63514 63479 a 63518 s s a"
private theorem mesh96to99LowPart176_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart176 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart170 : Tree := .split .a mesh96to99LowPart171 mesh96to99LowPart176
private theorem mesh96to99LowPart170_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart170 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart171_ok,mesh96to99LowPart176_ok⟩

private def mesh96to99LowPart178 : Tree := centroidTree%
  "F"
private theorem mesh96to99LowPart178_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart178 ⟨⟨77/256,21/64⟩,⟨0,1/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart181 : Tree := centroidTree%
  "63708 63691 a 63706 63689 a s 63678 a 63704 63687 a 63702 63685 a s 63674 a s 63644 63610 a 63640 63606 a s a"
private theorem mesh96to99LowPart181_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart181 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart182 : Tree := centroidTree%
  "63701 63684 a 63703 s 63671 a 63701 F a s 63636 63602 a F s a"
private theorem mesh96to99LowPart182_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart182 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart180 : Tree := .split .s mesh96to99LowPart181 mesh96to99LowPart182
private theorem mesh96to99LowPart180_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart180 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart181_ok,mesh96to99LowPart182_ok⟩

private def mesh96to99LowPart183 : Tree := centroidTree%
  "63575 63541 a 63571 63537 a s 63514 a 63567 63533 a F s 63506 a s"
private theorem mesh96to99LowPart183_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart183 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart179 : Tree := .split .a mesh96to99LowPart180 mesh96to99LowPart183
private theorem mesh96to99LowPart179_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart179 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart180_ok,mesh96to99LowPart183_ok⟩

private def mesh96to99LowPart177 : Tree := .split .r mesh96to99LowPart178 mesh96to99LowPart179
private theorem mesh96to99LowPart177_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart177 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart178_ok,mesh96to99LowPart179_ok⟩

private def mesh96to99LowPart169 : Tree := .split .s mesh96to99LowPart170 mesh96to99LowPart177
private theorem mesh96to99LowPart169_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart169 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart170_ok,mesh96to99LowPart177_ok⟩

private def mesh96to99LowPart184 : Tree := centroidTree%
  "8288008479"
private theorem mesh96to99LowPart184_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart184 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart168 : Tree := .split .r mesh96to99LowPart169 mesh96to99LowPart184
private theorem mesh96to99LowPart168_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart168 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart169_ok,mesh96to99LowPart184_ok⟩

private def mesh96to99LowPart185 : Tree := centroidTree%
  "F"
private theorem mesh96to99LowPart185_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart185 ⟨⟨77/256,21/64⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart167 : Tree := .split .r mesh96to99LowPart168 mesh96to99LowPart185
private theorem mesh96to99LowPart167_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart167 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart168_ok,mesh96to99LowPart185_ok⟩

private def mesh96to99LowPart97 : Tree := .split .a mesh96to99LowPart98 mesh96to99LowPart167
private theorem mesh96to99LowPart97_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart97 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart98_ok,mesh96to99LowPart167_ok⟩

private def mesh96to99LowPart67 : Tree := .split .s mesh96to99LowPart68 mesh96to99LowPart97
private theorem mesh96to99LowPart67_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart67 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart68_ok,mesh96to99LowPart97_ok⟩

private def mesh96to99LowPart65 : Tree := .split .a mesh96to99LowPart66 mesh96to99LowPart67
private theorem mesh96to99LowPart65_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart65 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart66_ok,mesh96to99LowPart67_ok⟩

private def mesh96to99LowPart49 : Tree := .split .s mesh96to99LowPart50 mesh96to99LowPart65
private theorem mesh96to99LowPart49_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart49 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart50_ok,mesh96to99LowPart65_ok⟩

private def mesh96to99LowPart192 : Tree := centroidTree%
  "6694172756 6677395516 6727727097 a s"
private theorem mesh96to99LowPart192_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart192 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart193 : Tree := centroidTree%
  "6744504254 6761281393 6778058605 63338 63321 a s 6778058605 63338 63321 a s r s 33614026 r 63315 a a 6761281453 6778058635 6778058630 63368 s 6778058630 63368 s r s 33613853 r a"
  "63340 63306 a 63336 63301 a s 33613853 r a s"
private theorem mesh96to99LowPart193_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart193 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart191 : Tree := .split .a mesh96to99LowPart192 mesh96to99LowPart193
private theorem mesh96to99LowPart191_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart191 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart192_ok,mesh96to99LowPart193_ok⟩

private def mesh96to99LowPart196 : Tree := centroidTree%
  "6710949939 6744504363 s"
private theorem mesh96to99LowPart196_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart196 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart198 : Tree := centroidTree%
  "6744504304 6744504291 6778058689 a s 33613679 r"
private theorem mesh96to99LowPart198_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart198 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart199 : Tree := centroidTree%
  "6761281503 6778058715 63449 63431 a s 6778058715 63449 63431 a s r s 33613505 r 6778058685 63419 63402 a s 6778058685 63419 63402 a s r 63416 63399 a 63419 s 63416"
  "63399 a 63419 s r s 33613505 r a"
private theorem mesh96to99LowPart199_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart199 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart197 : Tree := .split .s mesh96to99LowPart198 mesh96to99LowPart199
private theorem mesh96to99LowPart197_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart197 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart198_ok,mesh96to99LowPart199_ok⟩

private def mesh96to99LowPart195 : Tree := .split .a mesh96to99LowPart196 mesh96to99LowPart197
private theorem mesh96to99LowPart195_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart195 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart196_ok,mesh96to99LowPart197_ok⟩

private def mesh96to99LowPart201 : Tree := centroidTree%
  "6778058660 63393 63376 a s 6778058660 63393 63376 a s r 63391 63374 a 63393 s 63391 63374 a 63393 s r s 33613679 r 63391 s 63366 33613679 r 63357 s"
  "a"
private theorem mesh96to99LowPart201_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart201 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart202 : Tree := centroidTree%
  "63331 63297 a 63327 63292 a s 33613679 r 63322 63287 a 63317 63283 a s 33613505 r s"
private theorem mesh96to99LowPart202_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart202 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart200 : Tree := .split .a mesh96to99LowPart201 mesh96to99LowPart202
private theorem mesh96to99LowPart200_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart200 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart201_ok,mesh96to99LowPart202_ok⟩

private def mesh96to99LowPart194 : Tree := .split .a mesh96to99LowPart195 mesh96to99LowPart200
private theorem mesh96to99LowPart194_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart194 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart195_ok,mesh96to99LowPart200_ok⟩

private def mesh96to99LowPart190 : Tree := .split .s mesh96to99LowPart191 mesh96to99LowPart194
private theorem mesh96to99LowPart190_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart190 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart191_ok,mesh96to99LowPart194_ok⟩

private def mesh96to99LowPart205 : Tree := centroidTree%
  "63281 63246 a 63276 63241 a s 33614026 r 63271 63237 a 63267 63232 a s 33613853 r s 63262 63227 a 63257 63222 a s 33613679 r 63262 33613505 r s"
  "s"
private theorem mesh96to99LowPart205_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart205 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart206 : Tree := centroidTree%
  "63212 63177 a 63207 63172 a s 33614026 r 63211 33613853 r s 63201 s"
private theorem mesh96to99LowPart206_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart206 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart204 : Tree := .split .a mesh96to99LowPart205 mesh96to99LowPart206
private theorem mesh96to99LowPart204_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart204 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart205_ok,mesh96to99LowPart206_ok⟩

private def mesh96to99LowPart207 : Tree := centroidTree%
  "63151 63081 a 63141 63071 a s 63131 63061 a 63121 63050 a s s"
private theorem mesh96to99LowPart207_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart207 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart203 : Tree := .split .a mesh96to99LowPart204 mesh96to99LowPart207
private theorem mesh96to99LowPart203_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart203 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart204_ok,mesh96to99LowPart207_ok⟩

private def mesh96to99LowPart189 : Tree := .split .a mesh96to99LowPart190 mesh96to99LowPart203
private theorem mesh96to99LowPart189_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart189 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart190_ok,mesh96to99LowPart203_ok⟩

private def mesh96to99LowPart213 : Tree := centroidTree%
  "6761281563 6778058745 6778058740 63474 63457 a s 6778058740 63474 63457 a s r s 33613330 r a"
private theorem mesh96to99LowPart213_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart213 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart214 : Tree := centroidTree%
  "63446 63429 a 63444 63427 a s 63446 63429 a 63444 63427 a s r 63446 63442 63425 a 63444 s r s 33613330 r 63416 a"
private theorem mesh96to99LowPart214_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart214 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart212 : Tree := .split .a mesh96to99LowPart213 mesh96to99LowPart214
private theorem mesh96to99LowPart212_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart212 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart213_ok,mesh96to99LowPart214_ok⟩

private def mesh96to99LowPart217 : Tree := centroidTree%
  "6778058770 63504 63487 a s 6778058770 63504 63487 a s r 63502 63485 a 63500 63483 a s 6811613198 r s 33613155 r"
private theorem mesh96to99LowPart217_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart217 ⟨⟨21/64,679/2048⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart218 : Tree := centroidTree%
  "63472 63455 a 63470 63453 a s 63472 63455 a 63470 63453 a s r 63472 6861944812 r s 33613155 r"
private theorem mesh96to99LowPart218_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart218 ⟨⟨679/2048,343/1024⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart216 : Tree := .split .a mesh96to99LowPart217 mesh96to99LowPart218
private theorem mesh96to99LowPart216_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart216 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart217_ok,mesh96to99LowPart218_ok⟩

private def mesh96to99LowPart219 : Tree := centroidTree%
  "63442 63408 a 63438 63403 a s 33613155 r"
private theorem mesh96to99LowPart219_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart219 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart215 : Tree := .split .a mesh96to99LowPart216 mesh96to99LowPart219
private theorem mesh96to99LowPart215_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart215 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart216_ok,mesh96to99LowPart219_ok⟩

private def mesh96to99LowPart211 : Tree := .split .s mesh96to99LowPart212 mesh96to99LowPart215
private theorem mesh96to99LowPart211_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart211 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart212_ok,mesh96to99LowPart215_ok⟩

private def mesh96to99LowPart220 : Tree := centroidTree%
  "63382 63348 a 63378 63343 a s 33613330 r 63373 63339 a 63369 63334 a s 33613155 r s 63313 63278 a 63308 63273 a s 33613330 r 63313 33613155 r s"
  "a"
private theorem mesh96to99LowPart220_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart220 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart210 : Tree := .split .a mesh96to99LowPart211 mesh96to99LowPart220
private theorem mesh96to99LowPart210_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart210 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart211_ok,mesh96to99LowPart220_ok⟩

private def mesh96to99LowPart223 : Tree := centroidTree%
  "63498 63481 a 63496 63479 a s 6845167626 r 63498 6878722054 r s 33612979 r 63494 33612803 r s 63468 33612979 r 63459 s a"
private theorem mesh96to99LowPart223_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart223 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart224 : Tree := centroidTree%
  "63434 63399 a 63429 63395 a s 33612979 r 63425 63390 a 63421 63386 a s 33612803 r s"
private theorem mesh96to99LowPart224_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart224 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart222 : Tree := .split .a mesh96to99LowPart223 mesh96to99LowPart224
private theorem mesh96to99LowPart222_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart222 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart223_ok,mesh96to99LowPart224_ok⟩

private def mesh96to99LowPart225 : Tree := centroidTree%
  "63364 63330 a 63360 63325 a s 33612979 r 63364 33612803 r s 63304 a"
private theorem mesh96to99LowPart225_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart225 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart221 : Tree := .split .a mesh96to99LowPart222 mesh96to99LowPart225
private theorem mesh96to99LowPart221_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart221 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart222_ok,mesh96to99LowPart225_ok⟩

private def mesh96to99LowPart209 : Tree := .split .s mesh96to99LowPart210 mesh96to99LowPart221
private theorem mesh96to99LowPart209_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart209 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart210_ok,mesh96to99LowPart221_ok⟩

private def mesh96to99LowPart226 : Tree := centroidTree%
  "63252 63182 a 63243 63172 a s 63233 63163 a 63224 63153 a s s 63111 63040 a 63101 63030 a s 63091 63020 a 63100 s s a"
private theorem mesh96to99LowPart226_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart226 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart208 : Tree := .split .a mesh96to99LowPart209 mesh96to99LowPart226
private theorem mesh96to99LowPart208_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart208 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart209_ok,mesh96to99LowPart226_ok⟩

private def mesh96to99LowPart188 : Tree := .split .s mesh96to99LowPart189 mesh96to99LowPart208
private theorem mesh96to99LowPart188_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart188 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart189_ok,mesh96to99LowPart208_ok⟩

private def mesh96to99LowPart227 : Tree := centroidTree%
  "63010 62939 a 63000 62928 a s 62989 62917 a 62998 s s 62988 s 62888 a 62743 62597 a 62720 62573 a s 62697 62548 a 62674 62524 a s s"
  "a"
private theorem mesh96to99LowPart227_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart227 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart187 : Tree := .split .a mesh96to99LowPart188 mesh96to99LowPart227
private theorem mesh96to99LowPart187_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart187 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart188_ok,mesh96to99LowPart227_ok⟩

private def mesh96to99LowPart233 : Tree := centroidTree%
  "63485 63451 a 63481 63447 a s 33612626 r 63477 63443 a 63473 63438 a s 33612449 r s 63416 63382 a 63412 63377 a s 33612626 r 63408 63373 a 63412"
  "s 33612449 r s a"
private theorem mesh96to99LowPart233_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart233 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart234 : Tree := centroidTree%
  "63356 63285 a 63347 63276 a s"
private theorem mesh96to99LowPart234_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart234 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart232 : Tree := .split .a mesh96to99LowPart233 mesh96to99LowPart234
private theorem mesh96to99LowPart232_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart232 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart233_ok,mesh96to99LowPart234_ok⟩

private def mesh96to99LowPart235 : Tree := centroidTree%
  "63469 63434 a 63465 63430 a s 33612271 r 63461 63426 a 63456 63421 a s F r s 63408 33612271 r 63399 s a 63338 63267 a 63329 63258 a s"
  "a"
private theorem mesh96to99LowPart235_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart235 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart231 : Tree := .split .s mesh96to99LowPart232 mesh96to99LowPart235
private theorem mesh96to99LowPart231_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart231 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart232_ok,mesh96to99LowPart235_ok⟩

private def mesh96to99LowPart236 : Tree := centroidTree%
  "63215 63143 a 63205 63134 a s 63196 63124 a 63187 63114 a s s 63091 63071 s a"
private theorem mesh96to99LowPart236_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart236 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart230 : Tree := .split .a mesh96to99LowPart231 mesh96to99LowPart236
private theorem mesh96to99LowPart230_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart230 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart231_ok,mesh96to99LowPart236_ok⟩

private def mesh96to99LowPart237 : Tree := centroidTree%
  "63461 63391 a 63453 63382 a s 63444 63374 a F s s 63320 63249 a 63311 63240 a s 63303 63231 a F s s a 63196 63051 a F s"
  "a 6509623378 r 33611914 r"
private theorem mesh96to99LowPart237_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart237 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart229 : Tree := .split .s mesh96to99LowPart230 mesh96to99LowPart237
private theorem mesh96to99LowPart229_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart229 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart230_ok,mesh96to99LowPart237_ok⟩

private def mesh96to99LowPart238 : Tree := centroidTree%
  "62946 62799 a 62925 62777 a s 62904 62755 a 62883 62733 a s s 62650 62499 a 62669 s 62646 s a"
private theorem mesh96to99LowPart238_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart238 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart228 : Tree := .split .a mesh96to99LowPart229 mesh96to99LowPart238
private theorem mesh96to99LowPart228_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart228 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart229_ok,mesh96to99LowPart238_ok⟩

private def mesh96to99LowPart186 : Tree := .split .s mesh96to99LowPart187 mesh96to99LowPart228
private theorem mesh96to99LowPart186_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart186 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart187_ok,mesh96to99LowPart228_ok⟩

private def mesh96to99LowPart48 : Tree := .split .a mesh96to99LowPart49 mesh96to99LowPart186
private theorem mesh96to99LowPart48_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart48 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart49_ok,mesh96to99LowPart186_ok⟩

private def mesh96to99LowPart10 : Tree := .split .s mesh96to99LowPart11 mesh96to99LowPart48
private theorem mesh96to99LowPart10_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart11_ok,mesh96to99LowPart48_ok⟩

private def mesh96to99LowPart8 : Tree := .split .a mesh96to99LowPart9 mesh96to99LowPart10
private theorem mesh96to99LowPart8_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart9_ok,mesh96to99LowPart10_ok⟩

private def mesh96to99LowPart6 : Tree := .split .s mesh96to99LowPart7 mesh96to99LowPart8
private theorem mesh96to99LowPart6_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart7_ok,mesh96to99LowPart8_ok⟩

private def mesh96to99LowPart243 : Tree := centroidTree%
  "33615206"
private theorem mesh96to99LowPart243_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart243 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart245 : Tree := centroidTree%
  "61614 62027 62434 62231 62403 62262 a s a s 62027 62150 62007 a 62119 61974 a s s 61821 61896 61751 a s 61910 s a a s"
private theorem mesh96to99LowPart245_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart245 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart246 : Tree := centroidTree%
  "61614 61692 s 33615629 61479 s 61403 s a 61197 60987 a 61191 60899 a s 61109 33615244 a 61134 s s a"
private theorem mesh96to99LowPart246_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart246 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart244 : Tree := .split .a mesh96to99LowPart245 mesh96to99LowPart246
private theorem mesh96to99LowPart244_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart244 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart245_ok,mesh96to99LowPart246_ok⟩

private def mesh96to99LowPart242 : Tree := .split .s mesh96to99LowPart243 mesh96to99LowPart244
private theorem mesh96to99LowPart242_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart242 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart243_ok,mesh96to99LowPart244_ok⟩

private def mesh96to99LowPart247 : Tree := centroidTree%
  "60774 33615129 33614835 a 60715 s 60624 s s 33614346 60347 60327 s s 60224 s a 33614346 33614290 s 33614062 s 59527 a a"
private theorem mesh96to99LowPart247_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart247 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart241 : Tree := .split .a mesh96to99LowPart242 mesh96to99LowPart247
private theorem mesh96to99LowPart241_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart241 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart242_ok,mesh96to99LowPart247_ok⟩

private def mesh96to99LowPart252 : Tree := centroidTree%
  "62536 62622 62551 a s 62609 62538 a 62596 62525 a s s 62604 s 62553 s 62450 s 62494 62424 a 62502 s 62489 s 62462 s 62408 s 62300 s"
  "a"
private theorem mesh96to99LowPart252_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart252 ⟨⟨7/16,119/256⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart253 : Tree := centroidTree%
  "62375 62232 a 62347 62202 a s 62318 62173 a 62290 62143 a s s 62307 s 62195 s"
private theorem mesh96to99LowPart253_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart253 ⟨⟨119/256,63/128⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart251 : Tree := .split .a mesh96to99LowPart252 mesh96to99LowPart253
private theorem mesh96to99LowPart251_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart251 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart252_ok,mesh96to99LowPart253_ok⟩

private def mesh96to99LowPart254 : Tree := centroidTree%
  "62088 61942 a 62104 s 62073 s 62013 s 61891 s 61844 a"
private theorem mesh96to99LowPart254_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart254 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart250 : Tree := .split .a mesh96to99LowPart251 mesh96to99LowPart254
private theorem mesh96to99LowPart250_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart250 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart251_ok,mesh96to99LowPart254_ok⟩

private def mesh96to99LowPart255 : Tree := centroidTree%
  "61549 61249 a 61478 61173 a s 61509 s 61370 s 61054 a"
private theorem mesh96to99LowPart255_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart255 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart249 : Tree := .split .a mesh96to99LowPart250 mesh96to99LowPart255
private theorem mesh96to99LowPart249_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart249 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart250_ok,mesh96to99LowPart255_ok⟩

private def mesh96to99LowPart256 : Tree := centroidTree%
  "60442 33614247 a 33614692 33614043 a s 60314 s 59429 a"
private theorem mesh96to99LowPart256_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart256 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart248 : Tree := .split .a mesh96to99LowPart249 mesh96to99LowPart256
private theorem mesh96to99LowPart248_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart248 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart249_ok,mesh96to99LowPart256_ok⟩

private def mesh96to99LowPart240 : Tree := .split .s mesh96to99LowPart241 mesh96to99LowPart248
private theorem mesh96to99LowPart240_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart240 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart241_ok,mesh96to99LowPart248_ok⟩

private def mesh96to99LowPart257 : Tree := centroidTree%
  "33615206 61614 6509622238 s 6509621901 a s 33614346 6509620578 s 6509620106 a 6509621175 s a 6509622102 6509620854 a s"
private theorem mesh96to99LowPart257_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart257 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart239 : Tree := .split .r mesh96to99LowPart240 mesh96to99LowPart257
private theorem mesh96to99LowPart239_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart239 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart240_ok,mesh96to99LowPart257_ok⟩

private def mesh96to99LowPart5 : Tree := .split .a mesh96to99LowPart6 mesh96to99LowPart239
private theorem mesh96to99LowPart5_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart6_ok,mesh96to99LowPart239_ok⟩

private def mesh96to99LowPart3 : Tree := .split .s mesh96to99LowPart4 mesh96to99LowPart5
private theorem mesh96to99LowPart3_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart4_ok,mesh96to99LowPart5_ok⟩

private def mesh96to99LowPart258 : Tree := centroidTree%
  "33609677 33611625 33613463 33612557 33612813 s a s 33611625 33612061 33610977 a s a s 33609677 33610794 33609781 a 33610420 s 6509614673 a s a 33613392 33612817 a 33613370 s 33613106 s"
  "33612501 a 6509617234 a 6509618458 56078 a s 6509615937 a s"
private theorem mesh96to99LowPart258_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart258 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart2 : Tree := .split .a mesh96to99LowPart3 mesh96to99LowPart258
private theorem mesh96to99LowPart2_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart3_ok,mesh96to99LowPart258_ok⟩

private def mesh96to99LowPart0 : Tree := .split .s mesh96to99LowPart1 mesh96to99LowPart2
private theorem mesh96to99LowPart0_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart1_ok,mesh96to99LowPart2_ok⟩

private def mesh96to99LowPart260 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh96to99LowPart260_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart260 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart261 : Tree := centroidTree%
  "33607600 33608540 s 33607270 s 6509613530 a 33606484 33604794 a 33603112 33601000 a s a 6509611342 33601157 a s 33603091 33601377 a 33600166 s 33600765 33595963 s a 33596205 F a s"
  "a"
private theorem mesh96to99LowPart261_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart261 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99LowPart259 : Tree := .split .s mesh96to99LowPart260 mesh96to99LowPart261
private theorem mesh96to99LowPart259_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowPart259 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart260_ok,mesh96to99LowPart261_ok⟩

def mesh96to99LowTree : Tree := .split .a mesh96to99LowPart0 mesh96to99LowPart259
private theorem mesh96to99LowTree_ok : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99LowPart0_ok,mesh96to99LowPart259_ok⟩

theorem mesh96to99Low_accepted : Mesh.accepts markedRegister (1/32) mesh96to99Low mesh96to99LowTree mesh96to99Domain = true := mesh96to99LowTree_ok

def mesh96to99High : Band := ⟨95,98,1061/1000,4561/1000⟩

private def mesh96to99HighPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh96to99HighPart1_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh96to99HighPart4_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart7 : Tree := centroidTree%
  "62434"
private theorem mesh96to99HighPart7_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart9 : Tree := centroidTree%
  "J"
private theorem mesh96to99HighPart9_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart12 : Tree := centroidTree%
  "J J J J 3 F J 6593509606 a r s 6593509505 r s a a F r s"
private theorem mesh96to99HighPart12_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart14 : Tree := centroidTree%
  "62837 3 6694172416 a 6694172416 r s 62837 7633696113 a 7633696113 r 6962607673 7163934398 s 8170567110 F s a 6509623040 r s a 33611480 r"
private theorem mesh96to99HighPart14_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart18 : Tree := centroidTree%
  "6593509318 F 6576732293 6643841027 a r s F 6610286709 6694172658 a r F 6660618340 6778058720 a r s s F 6660618130 6794835725 a r F 6727726975 6912276217 a r s F 6828390253"
  "7096825573 a r F 6979385178 7382038225 a r s s a"
private theorem mesh96to99HighPart18_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart18 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart19 : Tree := centroidTree%
  "7482701482 7935686293 s F F F a r F s s F a"
private theorem mesh96to99HighPart19_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart19 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart17 : Tree := .split .a mesh96to99HighPart18 mesh96to99HighPart19
private theorem mesh96to99HighPart17_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart17 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart18_ok,mesh96to99HighPart19_ok⟩

private def mesh96to99HighPart20 : Tree := centroidTree%
  "7382038689 6509623024 a"
private theorem mesh96to99HighPart20_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart20 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart16 : Tree := .split .r mesh96to99HighPart17 mesh96to99HighPart20
private theorem mesh96to99HighPart16_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart16 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart17_ok,mesh96to99HighPart20_ok⟩

private def mesh96to99HighPart21 : Tree := centroidTree%
  "33611408"
private theorem mesh96to99HighPart21_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart21 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart15 : Tree := .split .r mesh96to99HighPart16 mesh96to99HighPart21
private theorem mesh96to99HighPart15_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart15 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart16_ok,mesh96to99HighPart21_ok⟩

private def mesh96to99HighPart13 : Tree := .split .s mesh96to99HighPart14 mesh96to99HighPart15
private theorem mesh96to99HighPart13_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart14_ok,mesh96to99HighPart15_ok⟩

private def mesh96to99HighPart11 : Tree := .split .a mesh96to99HighPart12 mesh96to99HighPart13
private theorem mesh96to99HighPart11_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart12_ok,mesh96to99HighPart13_ok⟩

private def mesh96to99HighPart26 : Tree := centroidTree%
  "J"
private theorem mesh96to99HighPart26_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart26 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart28 : Tree := centroidTree%
  "J F J 6576732614 a r s 63588 r F J 6610287033 a r F 6593509929 6643841452 a r s 63556 r s"
private theorem mesh96to99HighPart28_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart28 ⟨⟨35/128,77/256⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart29 : Tree := centroidTree%
  "F 6593509718 6643841238 a r F 6610286920 6694172871 a r s 6694172768 r F 6660618554 6778058936 a r F 6727727404 6895499433 a r s 6895499328 r s"
private theorem mesh96to99HighPart29_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart29 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart27 : Tree := .split .a mesh96to99HighPart28 mesh96to99HighPart29
private theorem mesh96to99HighPart27_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart27 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart28_ok,mesh96to99HighPart29_ok⟩

private def mesh96to99HighPart25 : Tree := .split .a mesh96to99HighPart26 mesh96to99HighPart27
private theorem mesh96to99HighPart25_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart25 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart26_ok,mesh96to99HighPart27_ok⟩

private def mesh96to99HighPart30 : Tree := centroidTree%
  "F"
private theorem mesh96to99HighPart30_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart30 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart24 : Tree := .split .r mesh96to99HighPart25 mesh96to99HighPart30
private theorem mesh96to99HighPart24_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart24 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart25_ok,mesh96to99HighPart30_ok⟩

private def mesh96to99HighPart34 : Tree := centroidTree%
  "J J F J 457107 a r s s F J 6577715622 a r F 719240 6611270072 a r s F 719256 6661601738 a r F 6644496804 6728710620 a r s s"
  "a"
private theorem mesh96to99HighPart34_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart34 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart35 : Tree := centroidTree%
  "F 6627064349 6694173087 a r F 6677395985 6794836369 a r s F 6744504836 6912276868 a r F 6861945336 F a r s s F 6828390685 7063271577 a r F 6979385615 F a"
  "r s F F F a r F s s a"
private theorem mesh96to99HighPart35_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart35 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart33 : Tree := .split .a mesh96to99HighPart34 mesh96to99HighPart35
private theorem mesh96to99HighPart33_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart33 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart34_ok,mesh96to99HighPart35_ok⟩

private def mesh96to99HighPart36 : Tree := centroidTree%
  "63524 8288008224 a"
private theorem mesh96to99HighPart36_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart36 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart32 : Tree := .split .r mesh96to99HighPart33 mesh96to99HighPart36
private theorem mesh96to99HighPart32_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart32 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart33_ok,mesh96to99HighPart36_ok⟩

private def mesh96to99HighPart37 : Tree := centroidTree%
  "F"
private theorem mesh96to99HighPart37_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart37 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart31 : Tree := .split .r mesh96to99HighPart32 mesh96to99HighPart37
private theorem mesh96to99HighPart31_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart31 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart32_ok,mesh96to99HighPart37_ok⟩

private def mesh96to99HighPart23 : Tree := .split .s mesh96to99HighPart24 mesh96to99HighPart31
private theorem mesh96to99HighPart23_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart23 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart24_ok,mesh96to99HighPart31_ok⟩

private def mesh96to99HighPart41 : Tree := centroidTree%
  "F 6727727188 6895499215 a r F 6828390468 7063271357 a r s F 6962608179 7331706796 a r F 7180711971 F a r s s F 7197488967 F a r F F F a"
  "r s F s a 6509623392 r"
private theorem mesh96to99HighPart41_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart41 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart42 : Tree := centroidTree%
  "F 6509622944 r F 6509622903 r s"
private theorem mesh96to99HighPart42_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart42 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart40 : Tree := .split .a mesh96to99HighPart41 mesh96to99HighPart42
private theorem mesh96to99HighPart40_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart40 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart41_ok,mesh96to99HighPart42_ok⟩

private def mesh96to99HighPart43 : Tree := centroidTree%
  "33611336"
private theorem mesh96to99HighPart43_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart43 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart39 : Tree := .split .r mesh96to99HighPart40 mesh96to99HighPart43
private theorem mesh96to99HighPart39_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart39 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart40_ok,mesh96to99HighPart43_ok⟩

private def mesh96to99HighPart44 : Tree := centroidTree%
  "F F a F s F a 6509623328 6509623296 6509623036 a s 6509622863 6509622748 6509622450 a s a r 33611264 r"
private theorem mesh96to99HighPart44_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart44 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart38 : Tree := .split .s mesh96to99HighPart39 mesh96to99HighPart44
private theorem mesh96to99HighPart38_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart38 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart39_ok,mesh96to99HighPart44_ok⟩

private def mesh96to99HighPart22 : Tree := .split .a mesh96to99HighPart23 mesh96to99HighPart38
private theorem mesh96to99HighPart22_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart22 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart23_ok,mesh96to99HighPart38_ok⟩

private def mesh96to99HighPart10 : Tree := .split .s mesh96to99HighPart11 mesh96to99HighPart22
private theorem mesh96to99HighPart10_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart11_ok,mesh96to99HighPart22_ok⟩

private def mesh96to99HighPart8 : Tree := .split .a mesh96to99HighPart9 mesh96to99HighPart10
private theorem mesh96to99HighPart8_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart9_ok,mesh96to99HighPart10_ok⟩

private def mesh96to99HighPart6 : Tree := .split .s mesh96to99HighPart7 mesh96to99HighPart8
private theorem mesh96to99HighPart6_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart7_ok,mesh96to99HighPart8_ok⟩

private def mesh96to99HighPart46 : Tree := centroidTree%
  "33615206 61614 62027 62434 F a 6509622238 r s F 6509621831 r F 6509622086 r s a 33611552 r s 6509621418 6509621178 a 33611623 r 6509621591 6509621018 a 33611552 r s a"
  "s 6509620578 6509620106 a 6509620815 6509619669 a s a"
private theorem mesh96to99HighPart46_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart46 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart49 : Tree := centroidTree%
  "F F a F s 6509622579 r F 6509622027 r F 6509621968 r s a F 6509622480 r F 6509622431 r s 6509621909 a s 33611480 r 6509621452 61054 a 33611480 r"
  "6509621504 s a"
private theorem mesh96to99HighPart49_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart49 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart51 : Tree := centroidTree%
  "F 6509622381 r F 6509622332 r s 6509621790 a F 6509622283 r F 6509622233 r s F 6509621672 r F 6509621612 r s a s 6509621372 6509621035 F 6509620966 r s 6509620377"
  "a s a"
private theorem mesh96to99HighPart51_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart51 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart52 : Tree := centroidTree%
  "6509616708 F 33597973 F 33597879 F s a s a r"
private theorem mesh96to99HighPart52_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart52 ⟨⟨7/16,21/32⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart50 : Tree := .split .r mesh96to99HighPart51 mesh96to99HighPart52
private theorem mesh96to99HighPart50_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart50 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart51_ok,mesh96to99HighPart52_ok⟩

private def mesh96to99HighPart48 : Tree := .split .s mesh96to99HighPart49 mesh96to99HighPart50
private theorem mesh96to99HighPart48_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart48 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart49_ok,mesh96to99HighPart50_ok⟩

private def mesh96to99HighPart54 : Tree := centroidTree%
  "6509620854"
private theorem mesh96to99HighPart54_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart54 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart56 : Tree := centroidTree%
  "6509620118 F a"
private theorem mesh96to99HighPart56_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart56 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart58 : Tree := centroidTree%
  "33611336"
private theorem mesh96to99HighPart58_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart58 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart60 : Tree := centroidTree%
  "33611264"
private theorem mesh96to99HighPart60_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart60 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart62 : Tree := centroidTree%
  "6509616600"
private theorem mesh96to99HighPart62_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart62 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart64 : Tree := centroidTree%
  "33597832"
private theorem mesh96to99HighPart64_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart64 ⟨⟨21/32,7/8⟩,⟨3/4,7/8⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart65 : Tree := centroidTree%
  "F 33586228 F s 33586228 33586196 F s 33586196 F s a s a 33586228 33586196 33586180 F r s 33586196 33586180 F r s a s 33586228 33586196 33586180 F r"
  "s 33586196 33586180 F r s a s a a a"
private theorem mesh96to99HighPart65_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart65 ⟨⟨21/32,7/8⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart63 : Tree := .split .r mesh96to99HighPart64 mesh96to99HighPart65
private theorem mesh96to99HighPart63_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart63 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart64_ok,mesh96to99HighPart65_ok⟩

private def mesh96to99HighPart61 : Tree := .split .r mesh96to99HighPart62 mesh96to99HighPart63
private theorem mesh96to99HighPart61_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart61 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart62_ok,mesh96to99HighPart63_ok⟩

private def mesh96to99HighPart59 : Tree := .split .s mesh96to99HighPart60 mesh96to99HighPart61
private theorem mesh96to99HighPart59_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart59 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart60_ok,mesh96to99HighPart61_ok⟩

private def mesh96to99HighPart57 : Tree := .split .s mesh96to99HighPart58 mesh96to99HighPart59
private theorem mesh96to99HighPart57_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart57 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart58_ok,mesh96to99HighPart59_ok⟩

private def mesh96to99HighPart55 : Tree := .split .r mesh96to99HighPart56 mesh96to99HighPart57
private theorem mesh96to99HighPart55_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart55 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart56_ok,mesh96to99HighPart57_ok⟩

private def mesh96to99HighPart53 : Tree := .split .s mesh96to99HighPart54 mesh96to99HighPart55
private theorem mesh96to99HighPart53_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart53 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart54_ok,mesh96to99HighPart55_ok⟩

private def mesh96to99HighPart47 : Tree := .split .a mesh96to99HighPart48 mesh96to99HighPart53
private theorem mesh96to99HighPart47_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart47 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart48_ok,mesh96to99HighPart53_ok⟩

private def mesh96to99HighPart45 : Tree := .split .s mesh96to99HighPart46 mesh96to99HighPart47
private theorem mesh96to99HighPart45_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart45 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart46_ok,mesh96to99HighPart47_ok⟩

private def mesh96to99HighPart5 : Tree := .split .a mesh96to99HighPart6 mesh96to99HighPart45
private theorem mesh96to99HighPart5_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart6_ok,mesh96to99HighPart45_ok⟩

private def mesh96to99HighPart3 : Tree := .split .s mesh96to99HighPart4 mesh96to99HighPart5
private theorem mesh96to99HighPart3_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart4_ok,mesh96to99HighPart5_ok⟩

private def mesh96to99HighPart67 : Tree := centroidTree%
  "33609677 6509618835 6509618586 a s 6509618835 a"
private theorem mesh96to99HighPart67_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart67 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart70 : Tree := centroidTree%
  "6509620154"
private theorem mesh96to99HighPart70_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart70 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart72 : Tree := centroidTree%
  "6509619289"
private theorem mesh96to99HighPart72_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart72 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart74 : Tree := centroidTree%
  "6509618856"
private theorem mesh96to99HighPart74_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart74 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart76 : Tree := centroidTree%
  "F"
private theorem mesh96to99HighPart76_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart76 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart79 : Tree := centroidTree%
  "6509616636"
private theorem mesh96to99HighPart79_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart79 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart81 : Tree := centroidTree%
  "6509616600 F a"
private theorem mesh96to99HighPart81_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart81 ⟨⟨7/8,35/32⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart83 : Tree := centroidTree%
  "33597832"
private theorem mesh96to99HighPart83_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart83 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart86 : Tree := centroidTree%
  "33586228 33586196 33586180 C r s 33586196 33586180 C r s a s 33586228 33586196 33586180 C r s 33586196 33586180 C r s a s a"
private theorem mesh96to99HighPart86_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart86 ⟨⟨7/8,119/128⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart87 : Tree := centroidTree%
  "33586228 33586196 33586180 C r s 33586196 33586180 C r s a s 33586228 33586196 33586180 C r s 33586196 33586180 C r s a s a"
private theorem mesh96to99HighPart87_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart87 ⟨⟨119/128,63/64⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart85 : Tree := .split .a mesh96to99HighPart86 mesh96to99HighPart87
private theorem mesh96to99HighPart85_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart85 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart86_ok,mesh96to99HighPart87_ok⟩

private def mesh96to99HighPart89 : Tree := centroidTree%
  "33586228 33586196 33586180 C r s 33586196 33586180 C r s a s 33586228 33586196 F C r s 33586196 F C r s a s a"
private theorem mesh96to99HighPart89_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart89 ⟨⟨63/64,133/128⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart90 : Tree := centroidTree%
  "33586228 33586196 F C r s 33586196 F C r s a s 33586228 33586196 F C r s 33586196 F s a s a"
private theorem mesh96to99HighPart90_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart90 ⟨⟨133/128,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart88 : Tree := .split .a mesh96to99HighPart89 mesh96to99HighPart90
private theorem mesh96to99HighPart88_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart88 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart89_ok,mesh96to99HighPart90_ok⟩

private def mesh96to99HighPart84 : Tree := .split .a mesh96to99HighPart85 mesh96to99HighPart88
private theorem mesh96to99HighPart84_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart84 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart85_ok,mesh96to99HighPart88_ok⟩

private def mesh96to99HighPart82 : Tree := .split .r mesh96to99HighPart83 mesh96to99HighPart84
private theorem mesh96to99HighPart82_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart82 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart83_ok,mesh96to99HighPart84_ok⟩

private def mesh96to99HighPart80 : Tree := .split .r mesh96to99HighPart81 mesh96to99HighPart82
private theorem mesh96to99HighPart80_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart80 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart81_ok,mesh96to99HighPart82_ok⟩

private def mesh96to99HighPart78 : Tree := .split .s mesh96to99HighPart79 mesh96to99HighPart80
private theorem mesh96to99HighPart78_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart78 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart79_ok,mesh96to99HighPart80_ok⟩

private def mesh96to99HighPart91 : Tree := centroidTree%
  "54392 F 33597832 F 33586196 F s F a r F a s r F 33597832 F s F a r a s 33606902 F s F a a"
private theorem mesh96to99HighPart91_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart91 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart77 : Tree := .split .a mesh96to99HighPart78 mesh96to99HighPart91
private theorem mesh96to99HighPart77_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart77 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart78_ok,mesh96to99HighPart91_ok⟩

private def mesh96to99HighPart75 : Tree := .split .r mesh96to99HighPart76 mesh96to99HighPart77
private theorem mesh96to99HighPart75_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart75 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart76_ok,mesh96to99HighPart77_ok⟩

private def mesh96to99HighPart73 : Tree := .split .s mesh96to99HighPart74 mesh96to99HighPart75
private theorem mesh96to99HighPart73_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart73 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart74_ok,mesh96to99HighPart75_ok⟩

private def mesh96to99HighPart71 : Tree := .split .s mesh96to99HighPart72 mesh96to99HighPart73
private theorem mesh96to99HighPart71_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart71 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart72_ok,mesh96to99HighPart73_ok⟩

private def mesh96to99HighPart69 : Tree := .split .s mesh96to99HighPart70 mesh96to99HighPart71
private theorem mesh96to99HighPart69_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart69 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart70_ok,mesh96to99HighPart71_ok⟩

private def mesh96to99HighPart92 : Tree := centroidTree%
  "6509615937 6509614369 33606205 F s F a F a s s"
private theorem mesh96to99HighPart92_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart92 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart68 : Tree := .split .a mesh96to99HighPart69 mesh96to99HighPart92
private theorem mesh96to99HighPart68_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart68 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart69_ok,mesh96to99HighPart92_ok⟩

private def mesh96to99HighPart66 : Tree := .split .s mesh96to99HighPart67 mesh96to99HighPart68
private theorem mesh96to99HighPart66_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart66 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart67_ok,mesh96to99HighPart68_ok⟩

private def mesh96to99HighPart2 : Tree := .split .a mesh96to99HighPart3 mesh96to99HighPart66
private theorem mesh96to99HighPart2_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart3_ok,mesh96to99HighPart66_ok⟩

private def mesh96to99HighPart0 : Tree := .split .s mesh96to99HighPart1 mesh96to99HighPart2
private theorem mesh96to99HighPart0_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart1_ok,mesh96to99HighPart2_ok⟩

private def mesh96to99HighPart94 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh96to99HighPart94_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart94 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart95 : Tree := centroidTree%
  "6509616009 33606484 33604794 a 33603112 33601000 a s a 6509611342 F F a s 33601157 F s a s 33603091 33601377 a 33600166 s 33600765 33595963 s a F F a s"
  "a"
private theorem mesh96to99HighPart95_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart95 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh96to99HighPart93 : Tree := .split .s mesh96to99HighPart94 mesh96to99HighPart95
private theorem mesh96to99HighPart93_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighPart93 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart94_ok,mesh96to99HighPart95_ok⟩

def mesh96to99HighTree : Tree := .split .a mesh96to99HighPart0 mesh96to99HighPart93
private theorem mesh96to99HighTree_ok : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh96to99HighPart0_ok,mesh96to99HighPart93_ok⟩

theorem mesh96to99High_accepted : Mesh.accepts markedRegister (1) mesh96to99High mesh96to99HighTree mesh96to99Domain = true := mesh96to99HighTree_ok

theorem mesh96to99_bound {n : ℕ} (hn : 96 ≤ n) (hN : n ≤ 99) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨96,99,53,7/2,2250/1000⟩
  apply degreeBound_of_atlasWith (Mesh.accepts markedRegister) (Mesh.normalized marked_supports) e
    (.split 5 mesh96to99High mesh96to99HighTree (.low mesh96to99Low mesh96to99LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,mesh96to99High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^5 = 1/32 by norm_num]
  exact mesh96to99Low_accepted

end Borcea.FiniteExclusions.SharpLog
