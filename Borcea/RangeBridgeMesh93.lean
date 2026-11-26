import Borcea.SeventeenMeshPhysical
import Borcea.SeventeenFineOffsets

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover FiniteCells

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def mesh93to95Domain : Cell := ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

def mesh93to95Low : Band := ⟨92,94,2211/1000,4529/1000⟩

private def mesh93to95LowPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh93to95LowPart1_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh93to95LowPart4_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart7 : Tree := centroidTree%
  "62434"
private theorem mesh93to95LowPart7_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart9 : Tree := centroidTree%
  "J"
private theorem mesh93to95LowPart9_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart12 : Tree := centroidTree%
  "J J J J J J 6593509606 a s s a a s"
private theorem mesh93to95LowPart12_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart15 : Tree := centroidTree%
  "3 J 63037 6593509120 6660617984 a s a s"
private theorem mesh93to95LowPart15_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart15 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart18 : Tree := centroidTree%
  "62837"
private theorem mesh93to95LowPart18_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart18 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart20 : Tree := centroidTree%
  "62636"
private theorem mesh93to95LowPart20_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart20 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart22 : Tree := centroidTree%
  "62737 62837 62787 62812 62817 62799 a s 62812 62817 62799 a s r s 33616165 r a 62787 62761 a 33616165 r 62790 62755 a 33616083 r s a s"
private theorem mesh93to95LowPart22_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart22 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart23 : Tree := centroidTree%
  "62687 62732 62697 a s 33616329 r 62726 62691 a 62720 62685 a s 33616165 r s 62669 62633 a 62662 62627 a s 33616329 r 62666 s a"
private theorem mesh93to95LowPart23_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart23 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart21 : Tree := .split .a mesh93to95LowPart22 mesh93to95LowPart23
private theorem mesh93to95LowPart21_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart21 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart22_ok,mesh93to95LowPart23_ok⟩

private def mesh93to95LowPart19 : Tree := .split .s mesh93to95LowPart20 mesh93to95LowPart21
private theorem mesh93to95LowPart19_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart19 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart20_ok,mesh93to95LowPart21_ok⟩

private def mesh93to95LowPart17 : Tree := .split .a mesh93to95LowPart18 mesh93to95LowPart19
private theorem mesh93to95LowPart17_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart17 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart18_ok,mesh93to95LowPart19_ok⟩

private def mesh93to95LowPart27 : Tree := centroidTree%
  "6694172217"
private theorem mesh93to95LowPart27_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart27 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart29 : Tree := centroidTree%
  "6727726549 6744503815 6727726587 6761280984 a s 33615835 r s"
private theorem mesh93to95LowPart29_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart29 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart31 : Tree := centroidTree%
  "6761280967 6778058171 62903 62886 a s 6778058171 62903 62886 a s r 62901 62883 a 62898 62880 a s 62901 62883 a 62898 62880 a s r s 33615835 r s"
private theorem mesh93to95LowPart31_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart31 ⟨⟨413/1024,833/2048⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart32 : Tree := centroidTree%
  "6778058147 6778058142 62874 62857 a s 6778058142 62874 62857 a s r s 33616000 r 62872 62854 a 62869 62851 a s 62872 62854 a 62869 62851 a s r 62871 s"
  "33615835 r s"
private theorem mesh93to95LowPart32_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart32 ⟨⟨833/2048,105/256⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart30 : Tree := .split .a mesh93to95LowPart31 mesh93to95LowPart32
private theorem mesh93to95LowPart30_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart30 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart31_ok,mesh93to95LowPart32_ok⟩

private def mesh93to95LowPart28 : Tree := .split .a mesh93to95LowPart29 mesh93to95LowPart30
private theorem mesh93to95LowPart28_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart28 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart29_ok,mesh93to95LowPart30_ok⟩

private def mesh93to95LowPart26 : Tree := .split .a mesh93to95LowPart27 mesh93to95LowPart28
private theorem mesh93to95LowPart26_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart26 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart27_ok,mesh93to95LowPart28_ok⟩

private def mesh93to95LowPart34 : Tree := centroidTree%
  "6677395080 6744503876 a 6710949501 6761281081 6744503850 6778058247 a 33615420 r s a s"
private theorem mesh93to95LowPart34_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart34 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart37 : Tree := centroidTree%
  "6761281013 6778058224 s 33615669 r 6778058195 62927 62909 a s 6778058195 62927 62909 a s r 62924 62906 a 62921 62904 a s 62924 62906 a 62921 62904 a s r s"
  "33615669 r a"
private theorem mesh93to95LowPart37_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart37 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart38 : Tree := centroidTree%
  "62895 62877 a 62897 s 62895 62877 a 62897 s r 62894 s 33615669 r 62865 a"
private theorem mesh93to95LowPart38_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart38 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart36 : Tree := .split .a mesh93to95LowPart37 mesh93to95LowPart38
private theorem mesh93to95LowPart36_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart36 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart37_ok,mesh93to95LowPart38_ok⟩

private def mesh93to95LowPart40 : Tree := centroidTree%
  "62953 62936 a 62950 62933 a s 62953 62936 a 62950 62933 a s r 62947 62930 a 62945 62927 a s 62947 62930 a 62945 62927 a s r s 33615503"
  "r 62923 33615503 r a"
private theorem mesh93to95LowPart40_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart40 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart41 : Tree := centroidTree%
  "62888 62853 a 62883 62847 a s 33615503 r"
private theorem mesh93to95LowPart41_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart41 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart39 : Tree := .split .a mesh93to95LowPart40 mesh93to95LowPart41
private theorem mesh93to95LowPart39_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart39 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart40_ok,mesh93to95LowPart41_ok⟩

private def mesh93to95LowPart35 : Tree := .split .s mesh93to95LowPart36 mesh93to95LowPart39
private theorem mesh93to95LowPart35_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart35 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart36_ok,mesh93to95LowPart39_ok⟩

private def mesh93to95LowPart33 : Tree := .split .a mesh93to95LowPart34 mesh93to95LowPart35
private theorem mesh93to95LowPart33_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart33 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart34_ok,mesh93to95LowPart35_ok⟩

private def mesh93to95LowPart25 : Tree := .split .s mesh93to95LowPart26 mesh93to95LowPart33
private theorem mesh93to95LowPart25_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart25 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart26_ok,mesh93to95LowPart33_ok⟩

private def mesh93to95LowPart45 : Tree := centroidTree%
  "62848 62831 a 62846 62828 a s 62848 62831 a 62846 62828 a s r 62843 62825 a 62845 s 62843 62825 a 62845 s r s 33616000 r 62842 s 62819"
  "a"
private theorem mesh93to95LowPart45_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart45 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart46 : Tree := centroidTree%
  "62784 62749 a 62778 62743 a s 33616000 r 62772 62737 a 62766 62730 a s 33615835 r s"
private theorem mesh93to95LowPart46_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart46 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart44 : Tree := .split .a mesh93to95LowPart45 mesh93to95LowPart46
private theorem mesh93to95LowPart44_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart44 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart45_ok,mesh93to95LowPart46_ok⟩

private def mesh93to95LowPart47 : Tree := centroidTree%
  "62714 62678 a 62707 62672 a s 33616000 r 62712 s 62654 a"
private theorem mesh93to95LowPart47_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart47 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart43 : Tree := .split .a mesh93to95LowPart44 mesh93to95LowPart47
private theorem mesh93to95LowPart43_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart43 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart44_ok,mesh93to95LowPart47_ok⟩

private def mesh93to95LowPart48 : Tree := centroidTree%
  "62830 62795 a 62824 62789 a s 33615669 r 62818 62783 a 62812 62777 a s 33615503 r s 62760 62724 a 62764 s 33615669 r 62758 s a 62699 62628 a"
  "62687 62616 a s a"
private theorem mesh93to95LowPart48_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart48 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart42 : Tree := .split .s mesh93to95LowPart43 mesh93to95LowPart48
private theorem mesh93to95LowPart42_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart42 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart43_ok,mesh93to95LowPart48_ok⟩

private def mesh93to95LowPart24 : Tree := .split .a mesh93to95LowPart25 mesh93to95LowPart42
private theorem mesh93to95LowPart24_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart24 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart25_ok,mesh93to95LowPart42_ok⟩

private def mesh93to95LowPart16 : Tree := .split .s mesh93to95LowPart17 mesh93to95LowPart24
private theorem mesh93to95LowPart16_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart16 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart17_ok,mesh93to95LowPart24_ok⟩

private def mesh93to95LowPart14 : Tree := .split .a mesh93to95LowPart15 mesh93to95LowPart16
private theorem mesh93to95LowPart14_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart15_ok,mesh93to95LowPart16_ok⟩

private def mesh93to95LowPart52 : Tree := centroidTree%
  "6593509318 3 6610286595 a s"
private theorem mesh93to95LowPart52_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart52 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart54 : Tree := centroidTree%
  "6643840914 6694172543 s"
private theorem mesh93to95LowPart54_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart54 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart56 : Tree := centroidTree%
  "6694172429 6677395185 6727726765 a s"
private theorem mesh93to95LowPart56_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart56 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart58 : Tree := centroidTree%
  "6710949607 6744504029 s"
private theorem mesh93to95LowPart58_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart58 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart60 : Tree := centroidTree%
  "6744503971 6744503956 6778058353 a s 33615002 r"
private theorem mesh93to95LowPart60_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart60 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart62 : Tree := centroidTree%
  "6761281167 6778058378 63110 63093 a s 6778058378 63110 63093 a s r s 33614834 r"
private theorem mesh93to95LowPart62_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart62 ⟨⟨385/1024,777/2048⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart63 : Tree := centroidTree%
  "6778058348 63081 63063 a s 6778058348 63081 63063 a s r 63078 63061 a 63076 63058 a s 63078 63061 a 63076 63058 a s r s 33614834 r"
private theorem mesh93to95LowPart63_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart63 ⟨⟨777/2048,49/128⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart61 : Tree := .split .a mesh93to95LowPart62 mesh93to95LowPart63
private theorem mesh93to95LowPart61_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart61 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart62_ok,mesh93to95LowPart63_ok⟩

private def mesh93to95LowPart59 : Tree := .split .s mesh93to95LowPart60 mesh93to95LowPart61
private theorem mesh93to95LowPart59_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart59 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart60_ok,mesh93to95LowPart61_ok⟩

private def mesh93to95LowPart57 : Tree := .split .a mesh93to95LowPart58 mesh93to95LowPart59
private theorem mesh93to95LowPart57_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart57 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart58_ok,mesh93to95LowPart59_ok⟩

private def mesh93to95LowPart55 : Tree := .split .s mesh93to95LowPart56 mesh93to95LowPart57
private theorem mesh93to95LowPart55_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart55 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart56_ok,mesh93to95LowPart57_ok⟩

private def mesh93to95LowPart53 : Tree := .split .a mesh93to95LowPart54 mesh93to95LowPart55
private theorem mesh93to95LowPart53_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart53 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart54_ok,mesh93to95LowPart55_ok⟩

private def mesh93to95LowPart51 : Tree := .split .a mesh93to95LowPart52 mesh93to95LowPart53
private theorem mesh93to95LowPart51_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart51 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart52_ok,mesh93to95LowPart53_ok⟩

private def mesh93to95LowPart65 : Tree := centroidTree%
  "6593509493 6660618226 a 6627063908 6694172640 6677395399 6727726979 a s a s"
private theorem mesh93to95LowPart65_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart65 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart68 : Tree := centroidTree%
  "6710949723 6727726871 6744504078 6744504064 6761281245 a s 33614497 r s a"
private theorem mesh93to95LowPart68_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart68 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart71 : Tree := centroidTree%
  "6761281226 6761281191 6778058402 63135 63118 a s 6778058402 63135 63118 a s r s 33614666 r a"
private theorem mesh93to95LowPart71_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart71 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart72 : Tree := centroidTree%
  "63108 63090 a 63105 63088 a s 63108 63090 a 63105 63088 a s r 63103 63085 a 63105 s 63103 63085 a 63100 63083 a s r s 33614666 r 63078"
  "33614666 r a"
private theorem mesh93to95LowPart72_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart72 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart70 : Tree := .split .a mesh93to95LowPart71 mesh93to95LowPart72
private theorem mesh93to95LowPart70_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart70 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart71_ok,mesh93to95LowPart72_ok⟩

private def mesh93to95LowPart75 : Tree := centroidTree%
  "6778058432 63162 63145 a 63160 63142 a s 63162 63145 a 63160 63142 a s r s 33614497 r"
private theorem mesh93to95LowPart75_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart75 ⟨⟨189/512,763/2048⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart76 : Tree := centroidTree%
  "63132 63115 a 63130 63112 a s 63132 63115 a 63130 63112 a s r 63127 63110 a 63130 s 63127 63110 a 63130 s r s 33614497 r"
private theorem mesh93to95LowPart76_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart76 ⟨⟨763/2048,385/1024⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart74 : Tree := .split .a mesh93to95LowPart75 mesh93to95LowPart76
private theorem mesh93to95LowPart74_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart74 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart75_ok,mesh93to95LowPart76_ok⟩

private def mesh93to95LowPart77 : Tree := centroidTree%
  "63102 63067 a 63097 63062 a s 33614497 r"
private theorem mesh93to95LowPart77_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart77 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart73 : Tree := .split .a mesh93to95LowPart74 mesh93to95LowPart77
private theorem mesh93to95LowPart73_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart73 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart74_ok,mesh93to95LowPart77_ok⟩

private def mesh93to95LowPart69 : Tree := .split .s mesh93to95LowPart70 mesh93to95LowPart73
private theorem mesh93to95LowPart69_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart69 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart70_ok,mesh93to95LowPart73_ok⟩

private def mesh93to95LowPart67 : Tree := .split .a mesh93to95LowPart68 mesh93to95LowPart69
private theorem mesh93to95LowPart67_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart67 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart68_ok,mesh93to95LowPart69_ok⟩

private def mesh93to95LowPart80 : Tree := centroidTree%
  "6744504136 6761281275 6778058486 s 33614328 r 6778058456 63189 63172 a s 6778058456 63189 63172 a s r 63187 63170 a 63184 63167 a s 63187 63170 a 63184 63167 a s r"
  "s 33614328 r a a"
private theorem mesh93to95LowPart80_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart80 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart82 : Tree := centroidTree%
  "6761281334 6761281300 6778058511 63244 63227 a s 6778058511 63244 63227 a s r s 33614158 r a"
private theorem mesh93to95LowPart82_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart82 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart84 : Tree := centroidTree%
  "63217 63199 a 63214 63197 a s 63217 63199 a 63214 63197 a s r 63212 63194 a 63209 63192 a s 63212 63194 a 63209 63192 a s r s 33614158"
  "r"
private theorem mesh93to95LowPart84_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart84 ⟨⟨371/1024,749/2048⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart85 : Tree := centroidTree%
  "63182 63165 a 63179 63162 a s 63182 63165 a 63179 63162 a s r 63182 s 33614158 r"
private theorem mesh93to95LowPart85_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart85 ⟨⟨749/2048,189/512⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart83 : Tree := .split .a mesh93to95LowPart84 mesh93to95LowPart85
private theorem mesh93to95LowPart83_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart83 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart84_ok,mesh93to95LowPart85_ok⟩

private def mesh93to95LowPart81 : Tree := .split .a mesh93to95LowPart82 mesh93to95LowPart83
private theorem mesh93to95LowPart81_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart81 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart82_ok,mesh93to95LowPart83_ok⟩

private def mesh93to95LowPart79 : Tree := .split .s mesh93to95LowPart80 mesh93to95LowPart81
private theorem mesh93to95LowPart79_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart79 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart80_ok,mesh93to95LowPart81_ok⟩

private def mesh93to95LowPart87 : Tree := centroidTree%
  "63157 63140 a 63155 63137 a s 63157 63140 a 63155 63137 a s r 63157 63152 63135 a 63154 s r s 33614328 r 63152 s 63127 a"
private theorem mesh93to95LowPart87_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart87 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart88 : Tree := centroidTree%
  "63092 63057 a 63087 63052 a s 33614328 r 63082 63047 a 63077 63041 a s 33614158 r s"
private theorem mesh93to95LowPart88_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart88 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart86 : Tree := .split .a mesh93to95LowPart87 mesh93to95LowPart88
private theorem mesh93to95LowPart86_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart86 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart87_ok,mesh93to95LowPart88_ok⟩

private def mesh93to95LowPart78 : Tree := .split .a mesh93to95LowPart79 mesh93to95LowPart86
private theorem mesh93to95LowPart78_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart78 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart79_ok,mesh93to95LowPart86_ok⟩

private def mesh93to95LowPart66 : Tree := .split .s mesh93to95LowPart67 mesh93to95LowPart78
private theorem mesh93to95LowPart66_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart66 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart67_ok,mesh93to95LowPart78_ok⟩

private def mesh93to95LowPart64 : Tree := .split .a mesh93to95LowPart65 mesh93to95LowPart66
private theorem mesh93to95LowPart64_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart64 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart65_ok,mesh93to95LowPart66_ok⟩

private def mesh93to95LowPart50 : Tree := .split .s mesh93to95LowPart51 mesh93to95LowPart64
private theorem mesh93to95LowPart50_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart50 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart51_ok,mesh93to95LowPart64_ok⟩

private def mesh93to95LowPart95 : Tree := centroidTree%
  "6727726707 6761281133 s 33615337 r"
private theorem mesh93to95LowPart95_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart95 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart97 : Tree := centroidTree%
  "6778058276 6778058271 63003 62986 a s 6778058271 63003 62986 a s r s 33615337 r"
private theorem mesh93to95LowPart97_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart97 ⟨⟨399/1024,805/2048⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart98 : Tree := centroidTree%
  "62977 62959 a 62974 62956 a s 62977 62959 a 62974 62956 a s r 62971 62954 a 62973 s 62971 62954 a 62973 s r s 33615337 r"
private theorem mesh93to95LowPart98_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart98 ⟨⟨805/2048,203/512⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart96 : Tree := .split .a mesh93to95LowPart97 mesh93to95LowPart98
private theorem mesh93to95LowPart96_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart96 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart97_ok,mesh93to95LowPart98_ok⟩

private def mesh93to95LowPart94 : Tree := .split .a mesh93to95LowPart95 mesh93to95LowPart96
private theorem mesh93to95LowPart94_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart94 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart95_ok,mesh93to95LowPart96_ok⟩

private def mesh93to95LowPart99 : Tree := centroidTree%
  "6761281119 6778058300 63030 63013 a 63027 63010 a s 63030 63013 a 63027 63010 a s r s 33615170 r a 63001 62983 a 62998 62980 a s 63001 62983 a 62998"
  "62980 a s r 63000 s 33615170 r 62971 a a"
private theorem mesh93to95LowPart99_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart99 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart93 : Tree := .split .s mesh93to95LowPart94 mesh93to95LowPart99
private theorem mesh93to95LowPart93_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart93 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart94_ok,mesh93to95LowPart99_ok⟩

private def mesh93to95LowPart100 : Tree := centroidTree%
  "62947 62912 a 62941 62906 a s 33615337 r 62936 62901 a 62930 62895 a s 33615170 r s 62877 62842 a 62871 62836 a s 33615337 r 62865 62830 a 62870"
  "s 33615170 r s a"
private theorem mesh93to95LowPart100_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart100 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart92 : Tree := .split .a mesh93to95LowPart93 mesh93to95LowPart100
private theorem mesh93to95LowPart92_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart92 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart93_ok,mesh93to95LowPart100_ok⟩

private def mesh93to95LowPart105 : Tree := centroidTree%
  "6778058324 63057 63039 a s 6778058324 63057 63039 a s r 63054 63037 a 63051 63034 a s 63054 63037 a 63051 63034 a s r s 33615002 r"
private theorem mesh93to95LowPart105_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart105 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart106 : Tree := centroidTree%
  "63049 63031 a 63051 s 63049 63031 a 63051 s r 63048 s 33614834 r"
private theorem mesh93to95LowPart106_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart106 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart104 : Tree := .split .s mesh93to95LowPart105 mesh93to95LowPart106
private theorem mesh93to95LowPart104_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart104 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart105_ok,mesh93to95LowPart106_ok⟩

private def mesh93to95LowPart107 : Tree := centroidTree%
  "63025 63007 a 63022 63004 a s 63025 63007 a 63022 63004 a s r 63024 s 33615002 r 63019 s"
private theorem mesh93to95LowPart107_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart107 ⟨⟨791/2048,399/1024⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart103 : Tree := .split .a mesh93to95LowPart104 mesh93to95LowPart107
private theorem mesh93to95LowPart103_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart103 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart104_ok,mesh93to95LowPart107_ok⟩

private def mesh93to95LowPart108 : Tree := centroidTree%
  "62995 62960 a 62989 62954 a s 33615002 r 62984 62948 a 62978 62943 a s 33614834 r s"
private theorem mesh93to95LowPart108_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart108 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart102 : Tree := .split .a mesh93to95LowPart103 mesh93to95LowPart108
private theorem mesh93to95LowPart102_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart102 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart103_ok,mesh93to95LowPart108_ok⟩

private def mesh93to95LowPart109 : Tree := centroidTree%
  "62924 62889 a 62919 62884 a s 33615002 r 62913 62878 a 62918 s 33614834 r s 62864 a"
private theorem mesh93to95LowPart109_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart109 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart101 : Tree := .split .a mesh93to95LowPart102 mesh93to95LowPart109
private theorem mesh93to95LowPart101_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart101 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart102_ok,mesh93to95LowPart109_ok⟩

private def mesh93to95LowPart91 : Tree := .split .s mesh93to95LowPart92 mesh93to95LowPart101
private theorem mesh93to95LowPart91_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart91 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart92_ok,mesh93to95LowPart101_ok⟩

private def mesh93to95LowPart110 : Tree := centroidTree%
  "62817 62746 a 62805 62734 a s 62793 62722 a 62781 62710 a s s 62675 62603 a 62662 62590 a s 62650 62578 a 62659 s s a"
private theorem mesh93to95LowPart110_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart110 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart90 : Tree := .split .a mesh93to95LowPart91 mesh93to95LowPart110
private theorem mesh93to95LowPart90_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart90 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart91_ok,mesh93to95LowPart110_ok⟩

private def mesh93to95LowPart113 : Tree := centroidTree%
  "63043 63008 a 63038 63003 a s 33614666 r 63032 62997 a 63027 62992 a s 33614497 r s 63022 62986 a 63026 s 33614328 r 63021 s s 62973 62937 a"
  "62967 62932 a s 33614666 r 62972 s 62961 s a"
private theorem mesh93to95LowPart113_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart113 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart114 : Tree := centroidTree%
  "62912 62841 a 62901 62830 a s 62890 62818 a 62879 62807 a s s"
private theorem mesh93to95LowPart114_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart114 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart112 : Tree := .split .a mesh93to95LowPart113 mesh93to95LowPart114
private theorem mesh93to95LowPart112_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart112 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart113_ok,mesh93to95LowPart114_ok⟩

private def mesh93to95LowPart115 : Tree := centroidTree%
  "62770 62698 a 62758 62686 a s 62746 62674 a 62755 s s 62646 a"
private theorem mesh93to95LowPart115_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart115 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart111 : Tree := .split .a mesh93to95LowPart112 mesh93to95LowPart115
private theorem mesh93to95LowPart111_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart111 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart112_ok,mesh93to95LowPart115_ok⟩

private def mesh93to95LowPart89 : Tree := .split .s mesh93to95LowPart90 mesh93to95LowPart111
private theorem mesh93to95LowPart89_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart89 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart90_ok,mesh93to95LowPart111_ok⟩

private def mesh93to95LowPart49 : Tree := .split .a mesh93to95LowPart50 mesh93to95LowPart89
private theorem mesh93to95LowPart49_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart49 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart50_ok,mesh93to95LowPart89_ok⟩

private def mesh93to95LowPart13 : Tree := .split .s mesh93to95LowPart14 mesh93to95LowPart49
private theorem mesh93to95LowPart13_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart14_ok,mesh93to95LowPart49_ok⟩

private def mesh93to95LowPart11 : Tree := .split .a mesh93to95LowPart12 mesh93to95LowPart13
private theorem mesh93to95LowPart11_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart12_ok,mesh93to95LowPart13_ok⟩

private def mesh93to95LowPart119 : Tree := centroidTree%
  "J"
private theorem mesh93to95LowPart119_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart119 ⟨⟨7/32,35/128⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart121 : Tree := centroidTree%
  "J 3 6610286806 a 6593509704 6660618439 a s a"
private theorem mesh93to95LowPart121_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart121 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart123 : Tree := centroidTree%
  "J 6593509817 a 6578043365 6627064236 a s"
private theorem mesh93to95LowPart123_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart123 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart125 : Tree := centroidTree%
  "6643841338 6660618540 6694172965 s s"
private theorem mesh93to95LowPart125_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart125 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart127 : Tree := centroidTree%
  "6694172856 6677395617 6727727198 a s"
private theorem mesh93to95LowPart127_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart127 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart129 : Tree := centroidTree%
  "6710950041 6744504465 s"
private theorem mesh93to95LowPart129_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart129 ⟨⟨161/512,329/1024⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart131 : Tree := centroidTree%
  "6744504406 6744504394 6761281576 a s 33612955 r"
private theorem mesh93to95LowPart131_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart131 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart134 : Tree := centroidTree%
  "6761281606 6778058818 6761281596 6778058795 a s 6778058818 r s"
private theorem mesh93to95LowPart134_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart134 ⟨⟨329/1024,665/2048⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart135 : Tree := centroidTree%
  "6778058784 3 6778058780 63517 63508 a s r 3 63515 63507 a 63514 63506 a s r s s 6778058767 3 6778058765 6794835980 s r s 3 63500 63492 a 63499 63491"
  "a s r 63500 s s a 6811613220 r"
private theorem mesh93to95LowPart135_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart135 ⟨⟨665/2048,21/64⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart133 : Tree := .split .a mesh93to95LowPart134 mesh93to95LowPart135
private theorem mesh93to95LowPart133_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart133 ⟨⟨329/1024,21/64⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart134_ok,mesh93to95LowPart135_ok⟩

private def mesh93to95LowPart136 : Tree := centroidTree%
  "33612781"
private theorem mesh93to95LowPart136_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart136 ⟨⟨329/1024,21/64⟩,⟨1/2,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart132 : Tree := .split .r mesh93to95LowPart133 mesh93to95LowPart136
private theorem mesh93to95LowPart132_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart132 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart133_ok,mesh93to95LowPart136_ok⟩

private def mesh93to95LowPart130 : Tree := .split .s mesh93to95LowPart131 mesh93to95LowPart132
private theorem mesh93to95LowPart130_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart130 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart131_ok,mesh93to95LowPart132_ok⟩

private def mesh93to95LowPart128 : Tree := .split .a mesh93to95LowPart129 mesh93to95LowPart130
private theorem mesh93to95LowPart128_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart128 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart129_ok,mesh93to95LowPart130_ok⟩

private def mesh93to95LowPart126 : Tree := .split .s mesh93to95LowPart127 mesh93to95LowPart128
private theorem mesh93to95LowPart126_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart126 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart127_ok,mesh93to95LowPart128_ok⟩

private def mesh93to95LowPart124 : Tree := .split .a mesh93to95LowPart125 mesh93to95LowPart126
private theorem mesh93to95LowPart124_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart124 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart125_ok,mesh93to95LowPart126_ok⟩

private def mesh93to95LowPart122 : Tree := .split .a mesh93to95LowPart123 mesh93to95LowPart124
private theorem mesh93to95LowPart122_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart122 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart123_ok,mesh93to95LowPart124_ok⟩

private def mesh93to95LowPart120 : Tree := .split .s mesh93to95LowPart121 mesh93to95LowPart122
private theorem mesh93to95LowPart120_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart120 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart121_ok,mesh93to95LowPart122_ok⟩

private def mesh93to95LowPart118 : Tree := .split .a mesh93to95LowPart119 mesh93to95LowPart120
private theorem mesh93to95LowPart118_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart118 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart119_ok,mesh93to95LowPart120_ok⟩

private def mesh93to95LowPart138 : Tree := centroidTree%
  "391714 6577584702 J 915814 a s 588083 915832 a 588099 915849 a s s a"
private theorem mesh93to95LowPart138_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart138 ⟨⟨7/32,35/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart141 : Tree := centroidTree%
  "6611597817 6660618655 a 6645152268 6694173059 6694172994 6710950203 6744504632 s F r s a a s"
private theorem mesh93to95LowPart141_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart141 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart144 : Tree := centroidTree%
  "6677395727 6727727308 a 6710950151 6744504509 6744504476 6761281688 6778058902 s 6778058904 r s 33612432 r a a s"
private theorem mesh93to95LowPart144_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart144 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart149 : Tree := centroidTree%
  "6744504450 6761281632 a 6761281662 6778058844 6778058838 F 6778058821 63558 63549 a s r a s a s"
private theorem mesh93to95LowPart149_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart149 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart151 : Tree := centroidTree%
  "6778058810 3 6778058808 6794836023 s r s 3 63531 63522 a 63530 63521 a s r 3 63529 63520 a 63528 63519 a s r s a 3 63513 63505 a 63512"
  "63504 a s r 63513 s 63498 a a"
private theorem mesh93to95LowPart151_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart151 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨31/32,497/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart152 : Tree := centroidTree%
  "3 63544 63535 a 63543 63534 a s r F 63542 63533 a 63541 63532 a s r s F 63527 63518 a 63525 63517 a s r 63527 s a 63511"
  "63494 a 63509 63492 a s a"
private theorem mesh93to95LowPart152_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart152 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨497/512,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart150 : Tree := .split .s mesh93to95LowPart151 mesh93to95LowPart152
private theorem mesh93to95LowPart150_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart150 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart151_ok,mesh93to95LowPart152_ok⟩

private def mesh93to95LowPart148 : Tree := .split .a mesh93to95LowPart149 mesh93to95LowPart150
private theorem mesh93to95LowPart148_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart148 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart149_ok,mesh93to95LowPart150_ok⟩

private def mesh93to95LowPart153 : Tree := centroidTree%
  "6878722201"
private theorem mesh93to95LowPart153_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart153 ⟨⟨161/512,21/64⟩,⟨1/4,1/2⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart147 : Tree := .split .r mesh93to95LowPart148 mesh93to95LowPart153
private theorem mesh93to95LowPart147_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart147 ⟨⟨161/512,21/64⟩,⟨0,1/2⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart148_ok,mesh93to95LowPart153_ok⟩

private def mesh93to95LowPart154 : Tree := centroidTree%
  "33612607"
private theorem mesh93to95LowPart154_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart154 ⟨⟨161/512,21/64⟩,⟨1/2,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart146 : Tree := .split .r mesh93to95LowPart147 mesh93to95LowPart154
private theorem mesh93to95LowPart146_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart146 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart147_ok,mesh93to95LowPart154_ok⟩

private def mesh93to95LowPart160 : Tree := centroidTree%
  "6778058874 6761281652 6778058851 a s"
private theorem mesh93to95LowPart160_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart160 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart161 : Tree := centroidTree%
  "F 63574 63565 a 63573 63564 a s r F 63572 63563 a 63571 63562 a s r s F 63557 63548 a 63556 63547 a s r F 63555 63546 a"
  "63554 63545 a s r s a"
private theorem mesh93to95LowPart161_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart161 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart159 : Tree := .split .a mesh93to95LowPart160 mesh93to95LowPart161
private theorem mesh93to95LowPart159_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart159 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart160_ok,mesh93to95LowPart161_ok⟩

private def mesh93to95LowPart163 : Tree := centroidTree%
  "6778058866 F 6778058864 6778058861 63592 a s r s F 63587 63578 a 63586 63577 a s r F 63585 63576 a 63584 63575 a s r s a"
private theorem mesh93to95LowPart163_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart163 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart164 : Tree := centroidTree%
  "F 63570 63561 a 63569 63560 a s r F 63568 63559 a 63567 63558 a s r s F 63553 63544 a 63552 63543 a s r 63553 s a"
private theorem mesh93to95LowPart164_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart164 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart162 : Tree := .split .a mesh93to95LowPart163 mesh93to95LowPart164
private theorem mesh93to95LowPart162_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart162 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart163_ok,mesh93to95LowPart164_ok⟩

private def mesh93to95LowPart158 : Tree := .split .s mesh93to95LowPart159 mesh93to95LowPart162
private theorem mesh93to95LowPart158_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart158 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart159_ok,mesh93to95LowPart162_ok⟩

private def mesh93to95LowPart165 : Tree := centroidTree%
  "F 63540 63531 a 63539 63530 a s r 63540 s 63538 s 63525 a 63507 63490 a 63505 63488 a s 63503 63486 a 63501 63484 a s s a"
private theorem mesh93to95LowPart165_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart165 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart157 : Tree := .split .a mesh93to95LowPart158 mesh93to95LowPart165
private theorem mesh93to95LowPart157_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart157 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart158_ok,mesh93to95LowPart165_ok⟩

private def mesh93to95LowPart166 : Tree := centroidTree%
  "6945831058"
private theorem mesh93to95LowPart166_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart166 ⟨⟨161/512,21/64⟩,⟨1/4,1/2⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart156 : Tree := .split .r mesh93to95LowPart157 mesh93to95LowPart166
private theorem mesh93to95LowPart156_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart156 ⟨⟨161/512,21/64⟩,⟨0,1/2⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart157_ok,mesh93to95LowPart166_ok⟩

private def mesh93to95LowPart167 : Tree := centroidTree%
  "33612432"
private theorem mesh93to95LowPart167_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart167 ⟨⟨161/512,21/64⟩,⟨1/2,1⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart155 : Tree := .split .r mesh93to95LowPart156 mesh93to95LowPart167
private theorem mesh93to95LowPart155_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart155 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart156_ok,mesh93to95LowPart167_ok⟩

private def mesh93to95LowPart145 : Tree := .split .s mesh93to95LowPart146 mesh93to95LowPart155
private theorem mesh93to95LowPart145_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart145 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart146_ok,mesh93to95LowPart155_ok⟩

private def mesh93to95LowPart143 : Tree := .split .a mesh93to95LowPart144 mesh93to95LowPart145
private theorem mesh93to95LowPart143_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart143 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart144_ok,mesh93to95LowPart145_ok⟩

private def mesh93to95LowPart173 : Tree := centroidTree%
  "6727727360 6744504573 s"
private theorem mesh93to95LowPart173_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart173 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart175 : Tree := centroidTree%
  "6761281718 6778058896 6778058879 a 6778058894 F 6794836091 63607 a r F 63614 63606 a r s a s a"
private theorem mesh93to95LowPart175_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart175 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart177 : Tree := centroidTree%
  "6761281710 6778058909 a 6778058924 F 6778058907 6778058904 6794836112 a s r a s"
private theorem mesh93to95LowPart177_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart177 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart178 : Tree := centroidTree%
  "6794836106 F 6794836104 63627 s r s F 6794836098 6794836097 s r 63620 s a F 63613 63605 a 63612 63604 a s r F 63611 63603 a 63610 63602 a s"
  "r s a"
private theorem mesh93to95LowPart178_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart178 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart176 : Tree := .split .a mesh93to95LowPart177 mesh93to95LowPart178
private theorem mesh93to95LowPart176_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart176 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart177_ok,mesh93to95LowPart178_ok⟩

private def mesh93to95LowPart174 : Tree := .split .s mesh93to95LowPart175 mesh93to95LowPart176
private theorem mesh93to95LowPart174_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart174 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart175_ok,mesh93to95LowPart176_ok⟩

private def mesh93to95LowPart172 : Tree := .split .a mesh93to95LowPart173 mesh93to95LowPart174
private theorem mesh93to95LowPart172_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart172 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart173_ok,mesh93to95LowPart174_ok⟩

private def mesh93to95LowPart181 : Tree := centroidTree%
  "6744504561 6761281774 6744504552 6778058967 a s s"
private theorem mesh93to95LowPart181_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart181 ⟨⟨77/256,623/2048⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart183 : Tree := centroidTree%
  "6761281744 6761281738 6778058937 a s"
private theorem mesh93to95LowPart183_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart183 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart184 : Tree := centroidTree%
  "6778058952 F 6778058935 6794836149 6794836140 a s r a F 6778058950 6778058948 6794836155 a s r F 6794836148 6794836148 r 63670 63665 a 63669 63665 a s 6794836147 r s r F"
  "6794836139 6794836138 6794836138 r s r a a s"
private theorem mesh93to95LowPart184_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart184 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart182 : Tree := .split .s mesh93to95LowPart183 mesh93to95LowPart184
private theorem mesh93to95LowPart182_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart182 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart183_ok,mesh93to95LowPart184_ok⟩

private def mesh93to95LowPart180 : Tree := .split .a mesh93to95LowPart181 mesh93to95LowPart182
private theorem mesh93to95LowPart180_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart180 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart181_ok,mesh93to95LowPart182_ok⟩

private def mesh93to95LowPart187 : Tree := centroidTree%
  "6778058922 6794836119 F 6794836111 63634 6794836110 63633 s r s r a a F 6778058918 6794836126 a 6778058917 6794836125 a s r F 6794836117 63641 6811613333 r s r 63633 a a"
  "s"
private theorem mesh93to95LowPart187_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart187 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart188 : Tree := centroidTree%
  "F 63626 63618 a 63625 63617 a s r F 63624 63616 a 63623 63615 a s r s F 63609 63601 a 63608 63600 a s r F 63607 63599 a"
  "63606 63598 a s r s a"
private theorem mesh93to95LowPart188_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart188 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart186 : Tree := .split .a mesh93to95LowPart187 mesh93to95LowPart188
private theorem mesh93to95LowPart186_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart186 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart187_ok,mesh93to95LowPart188_ok⟩

private def mesh93to95LowPart191 : Tree := centroidTree%
  "F 6794836133 6794836132 s r F 63648 6794836124 r 63647 s r a F 63640 63631 a 63639 63630 a s r a"
private theorem mesh93to95LowPart191_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart191 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨503/512,1007/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart192 : Tree := centroidTree%
  "F 6794836131 63654 s 6811613347 r 63654 6811613346 r s r 63646 a F 63638 63629 a 63637 63628 a s r a"
private theorem mesh93to95LowPart192_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart192 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart190 : Tree := .split .s mesh93to95LowPart191 mesh93to95LowPart192
private theorem mesh93to95LowPart190_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart190 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart191_ok,mesh93to95LowPart192_ok⟩

private def mesh93to95LowPart193 : Tree := centroidTree%
  "F 63623 63614 a 63622 63613 a s r F 63621 63612 a 63620 63611 a s r s F 63605 63597 a 63605 63596 a s r 63606 s a"
private theorem mesh93to95LowPart193_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart193 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart189 : Tree := .split .a mesh93to95LowPart190 mesh93to95LowPart193
private theorem mesh93to95LowPart189_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart189 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart190_ok,mesh93to95LowPart193_ok⟩

private def mesh93to95LowPart185 : Tree := .split .s mesh93to95LowPart186 mesh93to95LowPart189
private theorem mesh93to95LowPart185_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart185 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart186_ok,mesh93to95LowPart189_ok⟩

private def mesh93to95LowPart179 : Tree := .split .a mesh93to95LowPart180 mesh93to95LowPart185
private theorem mesh93to95LowPart179_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart179 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart180_ok,mesh93to95LowPart185_ok⟩

private def mesh93to95LowPart171 : Tree := .split .s mesh93to95LowPart172 mesh93to95LowPart179
private theorem mesh93to95LowPart171_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart171 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart172_ok,mesh93to95LowPart179_ok⟩

private def mesh93to95LowPart198 : Tree := centroidTree%
  "F 63600 63591 a 63599 63591 a s r F 63598 63590 a 63597 63589 a s r s F 63583 63574 a 63582 63573 a s r F 63581 63572 a"
  "63580 63571 a s r s a"
private theorem mesh93to95LowPart198_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart198 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart199 : Tree := centroidTree%
  "F 63566 63557 a 63565 63556 a s r 63566 s 63551 a"
private theorem mesh93to95LowPart199_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart199 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart197 : Tree := .split .a mesh93to95LowPart198 mesh93to95LowPart199
private theorem mesh93to95LowPart197_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart197 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart198_ok,mesh93to95LowPart199_ok⟩

private def mesh93to95LowPart200 : Tree := centroidTree%
  "F 63596 63588 a 63595 63587 a s r F 63594 63586 a 63593 63585 a s r s F 63579 63570 a 63580 s r 63579 s a 63564 63547 a"
  "63562 63545 a s a"
private theorem mesh93to95LowPart200_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart200 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart196 : Tree := .split .s mesh93to95LowPart197 mesh93to95LowPart200
private theorem mesh93to95LowPart196_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart196 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart197_ok,mesh93to95LowPart200_ok⟩

private def mesh93to95LowPart201 : Tree := centroidTree%
  "63534 63516 a 63532 63514 a s 63530 63512 a 63528 63510 a s s 63499 63482 a 63497 63480 a s 63499 63497 s s a"
private theorem mesh93to95LowPart201_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart201 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart195 : Tree := .split .a mesh93to95LowPart196 mesh93to95LowPart201
private theorem mesh93to95LowPart195_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart195 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart196_ok,mesh93to95LowPart201_ok⟩

private def mesh93to95LowPart203 : Tree := centroidTree%
  "F 63592 63584 a 63593 s r 63592 s 63590 s 63577 a 63560 63543 a 63558 63541 a s 63556 63539 a 63554 63537 a s s a"
private theorem mesh93to95LowPart203_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart203 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart204 : Tree := centroidTree%
  "63526 63508 a 63524 63506 a s 63522 63504 a 63524 s s 63495 a"
private theorem mesh93to95LowPart204_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart204 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart202 : Tree := .split .a mesh93to95LowPart203 mesh93to95LowPart204
private theorem mesh93to95LowPart202_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart202 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart203_ok,mesh93to95LowPart204_ok⟩

private def mesh93to95LowPart194 : Tree := .split .s mesh93to95LowPart195 mesh93to95LowPart202
private theorem mesh93to95LowPart194_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart194 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart195_ok,mesh93to95LowPart202_ok⟩

private def mesh93to95LowPart170 : Tree := .split .a mesh93to95LowPart171 mesh93to95LowPart194
private theorem mesh93to95LowPart170_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart170 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart171_ok,mesh93to95LowPart194_ok⟩

private def mesh93to95LowPart205 : Tree := centroidTree%
  "7147157805"
private theorem mesh93to95LowPart205_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart205 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart169 : Tree := .split .r mesh93to95LowPart170 mesh93to95LowPart205
private theorem mesh93to95LowPart169_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart169 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart170_ok,mesh93to95LowPart205_ok⟩

private def mesh93to95LowPart206 : Tree := centroidTree%
  "33612256"
private theorem mesh93to95LowPart206_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart206 ⟨⟨77/256,21/64⟩,⟨1/2,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart168 : Tree := .split .r mesh93to95LowPart169 mesh93to95LowPart206
private theorem mesh93to95LowPart168_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart168 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart169_ok,mesh93to95LowPart206_ok⟩

private def mesh93to95LowPart142 : Tree := .split .s mesh93to95LowPart143 mesh93to95LowPart168
private theorem mesh93to95LowPart142_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart142 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart143_ok,mesh93to95LowPart168_ok⟩

private def mesh93to95LowPart140 : Tree := .split .a mesh93to95LowPart141 mesh93to95LowPart142
private theorem mesh93to95LowPart140_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart140 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart141_ok,mesh93to95LowPart142_ok⟩

private def mesh93to95LowPart212 : Tree := centroidTree%
  "6677395972 1112373 6712261024 a s"
private theorem mesh93to95LowPart212_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart212 ⟨⟨35/128,147/512⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart214 : Tree := centroidTree%
  "6727727478 6727727405 6761281804 a 6761281833 6761281800 6778059010 6778058994 a s a s a"
private theorem mesh93to95LowPart214_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart214 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart216 : Tree := centroidTree%
  "6744504687 6744504677 6761281860 a s"
private theorem mesh93to95LowPart216_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart216 ⟨⟨147/512,301/1024⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart219 : Tree := centroidTree%
  "6761281830 6761281824 6778059024 a s"
private theorem mesh93to95LowPart219_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart219 ⟨⟨301/1024,609/2048⟩,⟨0,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart221 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart221_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart221 ⟨⟨609/2048,77/256⟩,⟨0,1/8⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart224 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart224_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart224 ⟨⟨609/2048,77/256⟩,⟨1/8,5/32⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart226 : Tree := centroidTree%
  "6778059009 6778059005 6794836213 a 6778059004 6778058995 6794836207 a 6778058994 6794836206 a s a s s"
private theorem mesh93to95LowPart226_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart226 ⟨⟨609/2048,1225/4096⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart228 : Tree := centroidTree%
  "6794836206 6794836198 a 6794836205 6778058988 6794836199 a s 6794836197 a s"
private theorem mesh93to95LowPart228_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart228 ⟨⟨1225/4096,77/256⟩,⟨5/32,3/16⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart229 : Tree := centroidTree%
  "6794836203 6794836199 a 6794836203 6794836199 a s 6794836196 63718 63714 a s a 6794836202 6794836198 63721 63719 a s a 6794836202 63721 63719 a 63721 s a s 63718 63714 a 63717"
  "63713 a s a s"
private theorem mesh93to95LowPart229_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart229 ⟨⟨1225/4096,77/256⟩,⟨5/32,3/16⟩,⟨1013/1024,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart227 : Tree := .split .s mesh93to95LowPart228 mesh93to95LowPart229
private theorem mesh93to95LowPart227_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart227 ⟨⟨1225/4096,77/256⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart228_ok,mesh93to95LowPart229_ok⟩

private def mesh93to95LowPart225 : Tree := .split .a mesh93to95LowPart226 mesh93to95LowPart227
private theorem mesh93to95LowPart225_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart225 ⟨⟨609/2048,77/256⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart226_ok,mesh93to95LowPart227_ok⟩

private def mesh93to95LowPart223 : Tree := .split .r mesh93to95LowPart224 mesh93to95LowPart225
private theorem mesh93to95LowPart223_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart223 ⟨⟨609/2048,77/256⟩,⟨1/8,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart224_ok,mesh93to95LowPart225_ok⟩

private def mesh93to95LowPart230 : Tree := centroidTree%
  "6811613445"
private theorem mesh93to95LowPart230_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart230 ⟨⟨609/2048,77/256⟩,⟨3/16,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart222 : Tree := .split .r mesh93to95LowPart223 mesh93to95LowPart230
private theorem mesh93to95LowPart222_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart222 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart223_ok,mesh93to95LowPart230_ok⟩

private def mesh93to95LowPart220 : Tree := .split .r mesh93to95LowPart221 mesh93to95LowPart222
private theorem mesh93to95LowPart220_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart220 ⟨⟨609/2048,77/256⟩,⟨0,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart221_ok,mesh93to95LowPart222_ok⟩

private def mesh93to95LowPart218 : Tree := .split .a mesh93to95LowPart219 mesh93to95LowPart220
private theorem mesh93to95LowPart218_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart218 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart219_ok,mesh93to95LowPart220_ok⟩

private def mesh93to95LowPart232 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart232_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart232 ⟨⟨301/1024,77/256⟩,⟨0,1/8⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart235 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart235_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart235 ⟨⟨301/1024,77/256⟩,⟨1/8,5/32⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart237 : Tree := centroidTree%
  "6778059039 6778059022 6778059019 6794836227 a s a 6778059037 F a s"
private theorem mesh93to95LowPart237_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart237 ⟨⟨301/1024,609/2048⟩,⟨5/32,3/16⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart238 : Tree := centroidTree%
  "6794836219 6778059002 6794836214 a s 6794836210 6794836206 a 6794836209 6794836205 F s a s a F s 63725 63721 a F s 63717 F a F s a F s a F"
  "s"
private theorem mesh93to95LowPart238_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart238 ⟨⟨609/2048,77/256⟩,⟨5/32,3/16⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart236 : Tree := .split .a mesh93to95LowPart237 mesh93to95LowPart238
private theorem mesh93to95LowPart236_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart236 ⟨⟨301/1024,77/256⟩,⟨5/32,3/16⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart237_ok,mesh93to95LowPart238_ok⟩

private def mesh93to95LowPart234 : Tree := .split .r mesh93to95LowPart235 mesh93to95LowPart236
private theorem mesh93to95LowPart234_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart234 ⟨⟨301/1024,77/256⟩,⟨1/8,3/16⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart235_ok,mesh93to95LowPart236_ok⟩

private def mesh93to95LowPart239 : Tree := centroidTree%
  "6828390698"
private theorem mesh93to95LowPart239_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart239 ⟨⟨301/1024,77/256⟩,⟨3/16,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart233 : Tree := .split .r mesh93to95LowPart234 mesh93to95LowPart239
private theorem mesh93to95LowPart233_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart233 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart234_ok,mesh93to95LowPart239_ok⟩

private def mesh93to95LowPart231 : Tree := .split .r mesh93to95LowPart232 mesh93to95LowPart233
private theorem mesh93to95LowPart231_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart231 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart232_ok,mesh93to95LowPart233_ok⟩

private def mesh93to95LowPart217 : Tree := .split .s mesh93to95LowPart218 mesh93to95LowPart231
private theorem mesh93to95LowPart217_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart217 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart218_ok,mesh93to95LowPart231_ok⟩

private def mesh93to95LowPart215 : Tree := .split .a mesh93to95LowPart216 mesh93to95LowPart217
private theorem mesh93to95LowPart215_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart215 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart216_ok,mesh93to95LowPart217_ok⟩

private def mesh93to95LowPart213 : Tree := .split .s mesh93to95LowPart214 mesh93to95LowPart215
private theorem mesh93to95LowPart213_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart213 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart214_ok,mesh93to95LowPart215_ok⟩

private def mesh93to95LowPart211 : Tree := .split .a mesh93to95LowPart212 mesh93to95LowPart213
private theorem mesh93to95LowPart211_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart211 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart212_ok,mesh93to95LowPart213_ok⟩

private def mesh93to95LowPart241 : Tree := centroidTree%
  "1112393 6729038245 1243446 6745815401 a s F 1243451 6762592620 6762592616 6779369805 a s a 1243456 6779369835 6779369808 a 6779369838 6796147023 F a F s a s a s r s a"
private theorem mesh93to95LowPart241_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart241 ⟨⟨35/128,147/512⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart245 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart245_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart245 ⟨⟨147/512,301/1024⟩,⟨0,1/8⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart247 : Tree := centroidTree%
  "6761281889 6761281853 6778059052 a 6778059067 6778059050 F 6794836263 r 6794836255 a s a s a"
private theorem mesh93to95LowPart247_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart247 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart249 : Tree := centroidTree%
  "6761281882 6778059082 a 6761281881 6778059080 a s"
private theorem mesh93to95LowPart249_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart249 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart251 : Tree := centroidTree%
  "6778059065 6778059062 F 6794836270 r a s F 6794836263 r F 6794836254 r a F 6794836262 r F 6794836253 r a s a"
private theorem mesh93to95LowPart251_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart251 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart252 : Tree := centroidTree%
  "F 6794836278 r F 6794836269 r a F 6794836277 r F 6811613484 r a s F 6811613477 r F 6811613468 r a F 6811613476 r F 6811613468 r a s a"
private theorem mesh93to95LowPart252_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart252 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart250 : Tree := .split .s mesh93to95LowPart251 mesh93to95LowPart252
private theorem mesh93to95LowPart250_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart250 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart251_ok,mesh93to95LowPart252_ok⟩

private def mesh93to95LowPart248 : Tree := .split .a mesh93to95LowPart249 mesh93to95LowPart250
private theorem mesh93to95LowPart248_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart248 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart249_ok,mesh93to95LowPart250_ok⟩

private def mesh93to95LowPart246 : Tree := .split .s mesh93to95LowPart247 mesh93to95LowPart248
private theorem mesh93to95LowPart246_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart246 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart247_ok,mesh93to95LowPart248_ok⟩

private def mesh93to95LowPart244 : Tree := .split .r mesh93to95LowPart245 mesh93to95LowPart246
private theorem mesh93to95LowPart244_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart244 ⟨⟨147/512,301/1024⟩,⟨0,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart245_ok,mesh93to95LowPart246_ok⟩

private def mesh93to95LowPart254 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart254_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart254 ⟨⟨301/1024,77/256⟩,⟨0,1/8⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart258 : Tree := centroidTree%
  "6778059033 F 6794836241 r a 6778059032 F 6794836240 r a s F 6794836233 r F 6811613440 r a F 6811613448 r F 6811613439 r a s a"
private theorem mesh93to95LowPart258_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart258 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨127/128,1017/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart259 : Tree := centroidTree%
  "F 6794836248 r F 6794836239 r a F 6794836247 r F 6811613454 r a s F 6811613447 r F 6828390654 r a F 6811613446 r F 6828390653 r a s a"
private theorem mesh93to95LowPart259_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart259 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨1017/1024,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart257 : Tree := .split .s mesh93to95LowPart258 mesh93to95LowPart259
private theorem mesh93to95LowPart257_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart257 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart258_ok,mesh93to95LowPart259_ok⟩

private def mesh93to95LowPart261 : Tree := centroidTree%
  "F 6811613432 r F 6828390639 r a F 6828390647 r F 6845167854 r a s F 6845167847 r F 6845167838 r a F 6845167846 r F 6845167837 r a s a"
private theorem mesh93to95LowPart261_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart261 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨127/128,1017/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart262 : Tree := centroidTree%
  "F 6828390646 r F 6845167853 r a F 6845167861 r F 6845167853 r a s F 6861945061 r F 6861945053 r a F 6861945060 r F 6861945052 r a s a"
private theorem mesh93to95LowPart262_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart262 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨1017/1024,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart260 : Tree := .split .s mesh93to95LowPart261 mesh93to95LowPart262
private theorem mesh93to95LowPart260_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart260 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart261_ok,mesh93to95LowPart262_ok⟩

private def mesh93to95LowPart256 : Tree := .split .a mesh93to95LowPart257 mesh93to95LowPart260
private theorem mesh93to95LowPart256_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart256 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart257_ok,mesh93to95LowPart260_ok⟩

private def mesh93to95LowPart265 : Tree := centroidTree%
  "F 6811613462 r F 6811613453 r a F 6811613461 r F 6828390669 r a s F 6828390661 r F 6828390653 r a F 6828390660 r F 6845167868 r a s a"
private theorem mesh93to95LowPart265_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart265 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart266 : Tree := centroidTree%
  "F 6811613460 r F 6828390668 r a F 6828390675 r F 6828390667 r a s F 6845167875 r F 6845167867 r a F 6845167874 r F 6861945082 r a s a"
private theorem mesh93to95LowPart266_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart266 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart264 : Tree := .split .s mesh93to95LowPart265 mesh93to95LowPart266
private theorem mesh93to95LowPart264_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart264 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart265_ok,mesh93to95LowPart266_ok⟩

private def mesh93to95LowPart268 : Tree := centroidTree%
  "F 6845167860 r F 6861945068 r a F 6861945075 r F 6861945067 r a s F 6878722275 r 63711 a 63718 63710 a s a"
private theorem mesh93to95LowPart268_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart268 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart269 : Tree := centroidTree%
  "F 6861945074 r F 6878722282 r a F 6878722289 r F 6878722281 r a s 63717 63709 a 63717 63708 a s a"
private theorem mesh93to95LowPart269_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart269 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart267 : Tree := .split .s mesh93to95LowPart268 mesh93to95LowPart269
private theorem mesh93to95LowPart267_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart267 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart268_ok,mesh93to95LowPart269_ok⟩

private def mesh93to95LowPart263 : Tree := .split .a mesh93to95LowPart264 mesh93to95LowPart267
private theorem mesh93to95LowPart263_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart263 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart264_ok,mesh93to95LowPart267_ok⟩

private def mesh93to95LowPart255 : Tree := .split .s mesh93to95LowPart256 mesh93to95LowPart263
private theorem mesh93to95LowPart255_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart255 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart256_ok,mesh93to95LowPart263_ok⟩

private def mesh93to95LowPart253 : Tree := .split .r mesh93to95LowPart254 mesh93to95LowPart255
private theorem mesh93to95LowPart253_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart253 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart254_ok,mesh93to95LowPart255_ok⟩

private def mesh93to95LowPart243 : Tree := .split .a mesh93to95LowPart244 mesh93to95LowPart253
private theorem mesh93to95LowPart243_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart243 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart244_ok,mesh93to95LowPart253_ok⟩

private def mesh93to95LowPart271 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart271_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart271 ⟨⟨147/512,77/256⟩,⟨0,1/8⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart275 : Tree := centroidTree%
  "6778059095 6778059077 F 6794836284 r a F 6794836292 r F 6794836283 r a s a 6778059093 6778059091 F 6794836298 r a s F 6794836291 r F 6794836283 r a F 6794836290 r"
  "F 6811613498 r a s a s"
private theorem mesh93to95LowPart275_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart275 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart277 : Tree := centroidTree%
  "F 6794836276 r F 6811613483 r a F 6811613491 r F 6811613483 r a s F 6828390691 r F 6828390683 r a F 6828390690 r F 6828390682 r a s a"
private theorem mesh93to95LowPart277_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart277 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,1021/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart278 : Tree := centroidTree%
  "F 6811613490 r F 6828390698 r a F 6828390705 r F 6828390697 r a s F 6828390689 r F 6828390681 r a F 6845167905 r F 6845167896 r a s a"
private theorem mesh93to95LowPart278_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart278 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨1021/1024,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart276 : Tree := .split .s mesh93to95LowPart277 mesh93to95LowPart278
private theorem mesh93to95LowPart276_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart276 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart277_ok,mesh93to95LowPart278_ok⟩

private def mesh93to95LowPart274 : Tree := .split .a mesh93to95LowPart275 mesh93to95LowPart276
private theorem mesh93to95LowPart274_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart274 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart275_ok,mesh93to95LowPart276_ok⟩

private def mesh93to95LowPart280 : Tree := centroidTree%
  "F 6794836306 r F 6794836298 r a F 6794836305 r F 6794836297 r a s F 6811613505 r F 6811613497 r a F 6811613504 r F 6828390712 r a s a F"
  "s"
private theorem mesh93to95LowPart280_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart280 ⟨⟨147/512,595/2048⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart281 : Tree := centroidTree%
  "F 6828390704 r F 6845167912 r a F 6828390704 r F 6845167911 r a s F 6845167904 r F 6845167895 r a F 6861945119 r F 6861945110 r a s a F"
  "s"
private theorem mesh93to95LowPart281_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart281 ⟨⟨595/2048,301/1024⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart279 : Tree := .split .a mesh93to95LowPart280 mesh93to95LowPart281
private theorem mesh93to95LowPart279_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart279 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart280_ok,mesh93to95LowPart281_ok⟩

private def mesh93to95LowPart273 : Tree := .split .s mesh93to95LowPart274 mesh93to95LowPart279
private theorem mesh93to95LowPart273_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart273 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart274_ok,mesh93to95LowPart279_ok⟩

private def mesh93to95LowPart285 : Tree := centroidTree%
  "F 6828390674 r F 6845167882 r a F 6845167889 r F 6845167881 r a s F 6861945089 r F 6861945081 r a F 6861945089 r F 6878722296 r a s a"
private theorem mesh93to95LowPart285_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart285 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨255/256,1021/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart286 : Tree := centroidTree%
  "F 6845167889 r F 6861945096 r a F 6861945104 r F 6861945095 r a s F 6878722304 r F 6878722295 r a F 6878722303 r F 6895499510 r a s a"
private theorem mesh93to95LowPart286_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart286 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨1021/1024,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart284 : Tree := .split .s mesh93to95LowPart285 mesh93to95LowPart286
private theorem mesh93to95LowPart284_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart284 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart285_ok,mesh93to95LowPart286_ok⟩

private def mesh93to95LowPart287 : Tree := centroidTree%
  "F 6878722289 r 63724 a F 6895499504 r 63723 a s 63716 63707 a 63715 63706 a s a 63731 63722 a 63730 63721 a s 63714 63705 a 63713 63704 a"
  "s a s"
private theorem mesh93to95LowPart287_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart287 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart283 : Tree := .split .a mesh93to95LowPart284 mesh93to95LowPart287
private theorem mesh93to95LowPart283_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart283 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart284_ok,mesh93to95LowPart287_ok⟩

private def mesh93to95LowPart288 : Tree := centroidTree%
  "F 6861945103 r F 6878722310 r a F s F 6895499518 r F 6895499510 r a F s a F s 63729 63721 a F s 63712 63704 a F s a"
  "F s a"
private theorem mesh93to95LowPart288_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart288 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart282 : Tree := .split .s mesh93to95LowPart283 mesh93to95LowPart288
private theorem mesh93to95LowPart282_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart282 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart283_ok,mesh93to95LowPart288_ok⟩

private def mesh93to95LowPart272 : Tree := .split .a mesh93to95LowPart273 mesh93to95LowPart282
private theorem mesh93to95LowPart272_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart272 ⟨⟨147/512,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart273_ok,mesh93to95LowPart282_ok⟩

private def mesh93to95LowPart270 : Tree := .split .r mesh93to95LowPart271 mesh93to95LowPart272
private theorem mesh93to95LowPart270_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart270 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart271_ok,mesh93to95LowPart272_ok⟩

private def mesh93to95LowPart242 : Tree := .split .s mesh93to95LowPart243 mesh93to95LowPart270
private theorem mesh93to95LowPart242_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart242 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart243_ok,mesh93to95LowPart270_ok⟩

private def mesh93to95LowPart240 : Tree := .split .a mesh93to95LowPart241 mesh93to95LowPart242
private theorem mesh93to95LowPart240_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart240 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart241_ok,mesh93to95LowPart242_ok⟩

private def mesh93to95LowPart210 : Tree := .split .s mesh93to95LowPart211 mesh93to95LowPart240
private theorem mesh93to95LowPart210_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart210 ⟨⟨35/128,77/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart211_ok,mesh93to95LowPart240_ok⟩

private def mesh93to95LowPart289 : Tree := centroidTree%
  "6979385887"
private theorem mesh93to95LowPart289_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart289 ⟨⟨35/128,77/256⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart209 : Tree := .split .r mesh93to95LowPart210 mesh93to95LowPart289
private theorem mesh93to95LowPart209_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart209 ⟨⟨35/128,77/256⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart210_ok,mesh93to95LowPart289_ok⟩

private def mesh93to95LowPart290 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart290_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart290 ⟨⟨35/128,77/256⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart208 : Tree := .split .r mesh93to95LowPart209 mesh93to95LowPart290
private theorem mesh93to95LowPart208_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart208 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart209_ok,mesh93to95LowPart290_ok⟩

private def mesh93to95LowPart299 : Tree := centroidTree%
  "6761281766 6778058965 a 6778058980 6778058962 F 6794836169 6794836168 6794836168 r s r a a s"
private theorem mesh93to95LowPart299_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart299 ⟨⟨77/256,623/2048⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart302 : Tree := centroidTree%
  "F 6778058947 6794836162 s r F 6794836154 6794836154 s 6794836154 r 63676 63672 a 63676 63672 a s 6794836153 r s r a"
private theorem mesh93to95LowPart302_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart302 ⟨⟨623/2048,1253/4096⟩,⟨0,1/4⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart303 : Tree := centroidTree%
  "F 63669 63665 a 63668 63664 a s 6811613362 r 63668 63664 a 63668 s 6811613361 r s r F 63661 6811613353 r 63660 s r a"
private theorem mesh93to95LowPart303_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart303 ⟨⟨1253/4096,315/1024⟩,⟨0,1/4⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart301 : Tree := .split .a mesh93to95LowPart302 mesh93to95LowPart303
private theorem mesh93to95LowPart301_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart301 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart302_ok,mesh93to95LowPart303_ok⟩

private def mesh93to95LowPart304 : Tree := centroidTree%
  "F 6794836161 63683 63679 a s 63683 63679 a 63682 63678 a s s 63675 63671 a 63675 63671 a s 63674 63670 a 63674 63670 a s s a 63668 63659"
  "a 63667 63658 a s a 6828390599 r r"
private theorem mesh93to95LowPart304_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart304 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart300 : Tree := .split .s mesh93to95LowPart301 mesh93to95LowPart304
private theorem mesh93to95LowPart300_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart300 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart301_ok,mesh93to95LowPart304_ok⟩

private def mesh93to95LowPart298 : Tree := .split .a mesh93to95LowPart299 mesh93to95LowPart300
private theorem mesh93to95LowPart298_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart298 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart299_ok,mesh93to95LowPart300_ok⟩

private def mesh93to95LowPart307 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart307_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart307 ⟨⟨77/256,623/2048⟩,⟨0,1/8⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart310 : Tree := centroidTree%
  "6778058979 6778058976 6794836183 a s 6794836176 6794836175 63698 63693 a s s 63690 63686 a 63690 63686 a s 63690 63685 a 63689 63685 a s s a a"
private theorem mesh93to95LowPart310_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart310 ⟨⟨77/256,623/2048⟩,⟨1/8,3/16⟩,⟨505/512,1011/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart311 : Tree := centroidTree%
  "F F 6778058975 6794836183 a 6794836192 s 6811613390 6811613382 a 6828390607 s a r r"
private theorem mesh93to95LowPart311_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart311 ⟨⟨77/256,623/2048⟩,⟨1/8,3/16⟩,⟨1011/1024,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart309 : Tree := .split .s mesh93to95LowPart310 mesh93to95LowPart311
private theorem mesh93to95LowPart309_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart309 ⟨⟨77/256,623/2048⟩,⟨1/8,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart310_ok,mesh93to95LowPart311_ok⟩

private def mesh93to95LowPart312 : Tree := centroidTree%
  "6828390631"
private theorem mesh93to95LowPart312_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart312 ⟨⟨77/256,623/2048⟩,⟨3/16,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart308 : Tree := .split .r mesh93to95LowPart309 mesh93to95LowPart312
private theorem mesh93to95LowPart308_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart308 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart309_ok,mesh93to95LowPart312_ok⟩

private def mesh93to95LowPart306 : Tree := .split .r mesh93to95LowPart307 mesh93to95LowPart308
private theorem mesh93to95LowPart306_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart306 ⟨⟨77/256,623/2048⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart307_ok,mesh93to95LowPart308_ok⟩

private def mesh93to95LowPart315 : Tree := centroidTree%
  "F 63682 63678 a 63682 63677 a s 6811613375 r 63681 63677 a 63681 63676 a s 6811613374 r s r F 63681 6828390589 r 63680 6828390588 r s r s"
private theorem mesh93to95LowPart315_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart315 ⟨⟨623/2048,2499/8192⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart316 : Tree := centroidTree%
  "F 63674 63669 a 63674 s 6828390583 r 63674 6828390582 r s r F 63673 63672 s r s"
private theorem mesh93to95LowPart316_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart316 ⟨⟨2499/8192,1253/4096⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart314 : Tree := .split .a mesh93to95LowPart315 mesh93to95LowPart316
private theorem mesh93to95LowPart314_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart314 ⟨⟨623/2048,1253/4096⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart315_ok,mesh93to95LowPart316_ok⟩

private def mesh93to95LowPart317 : Tree := centroidTree%
  "F 63666 63658 a 63665 63657 a s r F 63664 63656 a 63663 63655 a s r s"
private theorem mesh93to95LowPart317_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart317 ⟨⟨1253/4096,315/1024⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart313 : Tree := .split .a mesh93to95LowPart314 mesh93to95LowPart317
private theorem mesh93to95LowPart313_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart313 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart314_ok,mesh93to95LowPart317_ok⟩

private def mesh93to95LowPart305 : Tree := .split .a mesh93to95LowPart306 mesh93to95LowPart313
private theorem mesh93to95LowPart305_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart305 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart306_ok,mesh93to95LowPart313_ok⟩

private def mesh93to95LowPart297 : Tree := .split .s mesh93to95LowPart298 mesh93to95LowPart305
private theorem mesh93to95LowPart297_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart297 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart298_ok,mesh93to95LowPart305_ok⟩

private def mesh93to95LowPart320 : Tree := centroidTree%
  "F 63653 63644 a 63652 63643 a s r F 63651 63642 a 63650 63641 a s r s F 63636 63627 a 63635 63626 a s r F 63634 63625 a"
  "63633 63624 a s r s a"
private theorem mesh93to95LowPart320_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart320 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart321 : Tree := centroidTree%
  "F 63619 63610 a 63618 63609 a s r 63619 s 63604 a"
private theorem mesh93to95LowPart321_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart321 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart319 : Tree := .split .a mesh93to95LowPart320 mesh93to95LowPart321
private theorem mesh93to95LowPart319_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart319 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart320_ok,mesh93to95LowPart321_ok⟩

private def mesh93to95LowPart322 : Tree := centroidTree%
  "F 63649 63641 a 63648 63640 a s r F 63647 63639 a 63646 63638 a s r s F 63632 63623 a 63631 63623 a s r 63632 s a 63617"
  "63600 a 63615 63598 a s a"
private theorem mesh93to95LowPart322_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart322 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart318 : Tree := .split .s mesh93to95LowPart319 mesh93to95LowPart322
private theorem mesh93to95LowPart318_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart318 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart319_ok,mesh93to95LowPart322_ok⟩

private def mesh93to95LowPart296 : Tree := .split .a mesh93to95LowPart297 mesh93to95LowPart318
private theorem mesh93to95LowPart296_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart296 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart297_ok,mesh93to95LowPart318_ok⟩

private def mesh93to95LowPart325 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart325_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart325 ⟨⟨77/256,315/1024⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart329 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart329_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart329 ⟨⟨77/256,315/1024⟩,⟨1/8,5/32⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart333 : Tree := centroidTree%
  "6794836189 6794836189 s 63704 63699 a 63703 63699 a s a 63711 63707 a 63711 63707 a s 63703 63699 a 63702 63698 a s a s"
private theorem mesh93to95LowPart333_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart333 ⟨⟨77/256,1239/4096⟩,⟨5/32,3/16⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart334 : Tree := centroidTree%
  "63710 63706 a 63710 63706 a s 63702 63698 a 63701 63697 a s a 63709 63705 a 63709 63705 a s 63701 63697 a 63701 F a s a s"
private theorem mesh93to95LowPart334_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart334 ⟨⟨77/256,1239/4096⟩,⟨5/32,3/16⟩,⟨1013/1024,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart332 : Tree := .split .s mesh93to95LowPart333 mesh93to95LowPart334
private theorem mesh93to95LowPart332_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart332 ⟨⟨77/256,1239/4096⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart333_ok,mesh93to95LowPart334_ok⟩

private def mesh93to95LowPart335 : Tree := centroidTree%
  "63695 63691 a 63695 63691 a s 63688 63687 s a 63694 63690 a 63694 63690 a s 63687 a s 63694 63686 a 63694 F a s s"
private theorem mesh93to95LowPart335_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart335 ⟨⟨1239/4096,623/2048⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart331 : Tree := .split .a mesh93to95LowPart332 mesh93to95LowPart335
private theorem mesh93to95LowPart331_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart331 ⟨⟨77/256,623/2048⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart332_ok,mesh93to95LowPart335_ok⟩

private def mesh93to95LowPart336 : Tree := centroidTree%
  "63679 63671 a 63678 63670 a s 63677 63669 a F s s 63662 63654 a 63661 63653 a s F F a F s s a"
private theorem mesh93to95LowPart336_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart336 ⟨⟨623/2048,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart330 : Tree := .split .a mesh93to95LowPart331 mesh93to95LowPart336
private theorem mesh93to95LowPart330_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart330 ⟨⟨77/256,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart331_ok,mesh93to95LowPart336_ok⟩

private def mesh93to95LowPart328 : Tree := .split .r mesh93to95LowPart329 mesh93to95LowPart330
private theorem mesh93to95LowPart328_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart328 ⟨⟨77/256,315/1024⟩,⟨1/8,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart329_ok,mesh93to95LowPart330_ok⟩

private def mesh93to95LowPart337 : Tree := centroidTree%
  "6895499499"
private theorem mesh93to95LowPart337_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart337 ⟨⟨77/256,315/1024⟩,⟨3/16,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart327 : Tree := .split .r mesh93to95LowPart328 mesh93to95LowPart337
private theorem mesh93to95LowPart327_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart327 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart328_ok,mesh93to95LowPart337_ok⟩

private def mesh93to95LowPart340 : Tree := centroidTree%
  "F 6828390618 r F 6828390609 r a F 6828390617 r F 6845167824 r a s F 6845167817 r 63684 a 63692 63683 a s a"
private theorem mesh93to95LowPart340_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart340 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨507/512,1015/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart341 : Tree := centroidTree%
  "F 6845167832 r 63699 a F 6845167831 r 63698 a s 63691 63682 a 63690 63681 a s a"
private theorem mesh93to95LowPart341_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart341 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨1015/1024,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart339 : Tree := .split .s mesh93to95LowPart340 mesh93to95LowPart341
private theorem mesh93to95LowPart339_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart339 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart340_ok,mesh93to95LowPart341_ok⟩

private def mesh93to95LowPart342 : Tree := centroidTree%
  "63676 63667 a 63675 63666 a s 63659 63650 a 63658 63649 a s a 63674 63665 a 63673 63664 a s 63657 63648 a 63658 s a s"
private theorem mesh93to95LowPart342_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart342 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart338 : Tree := .split .a mesh93to95LowPart339 mesh93to95LowPart342
private theorem mesh93to95LowPart338_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart338 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart339_ok,mesh93to95LowPart342_ok⟩

private def mesh93to95LowPart326 : Tree := .split .s mesh93to95LowPart327 mesh93to95LowPart338
private theorem mesh93to95LowPart326_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart326 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart327_ok,mesh93to95LowPart338_ok⟩

private def mesh93to95LowPart324 : Tree := .split .r mesh93to95LowPart325 mesh93to95LowPart326
private theorem mesh93to95LowPart324_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart324 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart325_ok,mesh93to95LowPart326_ok⟩

private def mesh93to95LowPart343 : Tree := centroidTree%
  "F 63645 63637 a 63644 63636 a s r 63645 s 63644 s 63630 a 63613 63596 a 63611 63594 a s 63609 63592 a 63607 63590 a s s a"
private theorem mesh93to95LowPart343_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart343 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart323 : Tree := .split .a mesh93to95LowPart324 mesh93to95LowPart343
private theorem mesh93to95LowPart323_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart323 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart324_ok,mesh93to95LowPart343_ok⟩

private def mesh93to95LowPart295 : Tree := .split .s mesh93to95LowPart296 mesh93to95LowPart323
private theorem mesh93to95LowPart295_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart295 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart296_ok,mesh93to95LowPart323_ok⟩

private def mesh93to95LowPart346 : Tree := centroidTree%
  "63587 63569 a 63585 63567 a s 63583 63565 a 63581 63564 a s s 63579 63562 a 63577 63560 a s 63575 63558 a 63573 63556 a s s s"
private theorem mesh93to95LowPart346_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart346 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart347 : Tree := centroidTree%
  "63552 63535 a 63550 63533 a s 63548 63531 a 63550 s s 63548 s"
private theorem mesh93to95LowPart347_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart347 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart345 : Tree := .split .a mesh93to95LowPart346 mesh93to95LowPart347
private theorem mesh93to95LowPart345_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart345 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart346_ok,mesh93to95LowPart347_ok⟩

private def mesh93to95LowPart348 : Tree := centroidTree%
  "63522 63487 a 63518 63483 a s 63514 63479 a 63510 63475 a s s"
private theorem mesh93to95LowPart348_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart348 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart344 : Tree := .split .a mesh93to95LowPart345 mesh93to95LowPart348
private theorem mesh93to95LowPart344_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart344 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart345_ok,mesh93to95LowPart348_ok⟩

private def mesh93to95LowPart294 : Tree := .split .a mesh93to95LowPart295 mesh93to95LowPart344
private theorem mesh93to95LowPart294_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart294 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart295_ok,mesh93to95LowPart344_ok⟩

private def mesh93to95LowPart350 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart350_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart350 ⟨⟨77/256,21/64⟩,⟨0,1/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart356 : Tree := centroidTree%
  "F 6861945046 r 63697 a 63705 63697 a s 63689 63680 a 63688 63680 a s a 63704 63696 a 63703 63695 a s 63687 63679 a 63686 63678 a s a"
  "s"
private theorem mesh93to95LowPart356_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart356 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart357 : Tree := centroidTree%
  "63672 63663 a 63671 63663 a s 63657 a 63670 63662 a 63671 s 63655 a s"
private theorem mesh93to95LowPart357_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart357 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart355 : Tree := .split .a mesh93to95LowPart356 mesh93to95LowPart357
private theorem mesh93to95LowPart355_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart355 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart356_ok,mesh93to95LowPart357_ok⟩

private def mesh93to95LowPart358 : Tree := centroidTree%
  "63702 63694 a 63701 63693 a s 63685 63677 a 63684 63676 a s a 63700 63692 a 63700 63691 a s 63683 63675 a 63683 63674 a s a s 63670"
  "63653 a 63668 63651 a s a"
private theorem mesh93to95LowPart358_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart358 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart354 : Tree := .split .s mesh93to95LowPart355 mesh93to95LowPart358
private theorem mesh93to95LowPart354_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart354 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart355_ok,mesh93to95LowPart358_ok⟩

private def mesh93to95LowPart359 : Tree := centroidTree%
  "63640 63623 a 63638 63621 a s 63606 63588 a 63604 63586 a s a 63636 63619 a 63634 63617 a s 63602 63584 a 63600 63583 a s a s"
private theorem mesh93to95LowPart359_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart359 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart353 : Tree := .split .a mesh93to95LowPart354 mesh93to95LowPart359
private theorem mesh93to95LowPart353_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart353 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart354_ok,mesh93to95LowPart359_ok⟩

private def mesh93to95LowPart361 : Tree := centroidTree%
  "63699 63690 a 63698 63689 a s 63682 63673 a 63683 s a 63697 63688 a 63696 63687 a s 63682 a s 63667 63649 a 63665 63648 a s a F"
  "s"
private theorem mesh93to95LowPart361_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart361 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart362 : Tree := centroidTree%
  "63632 63615 a 63630 63613 a s 63602 63600 s a F s"
private theorem mesh93to95LowPart362_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart362 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart360 : Tree := .split .a mesh93to95LowPart361 mesh93to95LowPart362
private theorem mesh93to95LowPart360_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart360 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart361_ok,mesh93to95LowPart362_ok⟩

private def mesh93to95LowPart352 : Tree := .split .s mesh93to95LowPart353 mesh93to95LowPart360
private theorem mesh93to95LowPart352_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart352 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart353_ok,mesh93to95LowPart360_ok⟩

private def mesh93to95LowPart363 : Tree := centroidTree%
  "63575 63541 a 63571 63537 a s 63506 63471 a 63502 63467 a s a 63567 63533 a F s 63498 F a F s a s"
private theorem mesh93to95LowPart363_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart363 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart351 : Tree := .split .a mesh93to95LowPart352 mesh93to95LowPart363
private theorem mesh93to95LowPart351_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart351 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart352_ok,mesh93to95LowPart363_ok⟩

private def mesh93to95LowPart349 : Tree := .split .r mesh93to95LowPart350 mesh93to95LowPart351
private theorem mesh93to95LowPart349_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart349 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart350_ok,mesh93to95LowPart351_ok⟩

private def mesh93to95LowPart293 : Tree := .split .s mesh93to95LowPart294 mesh93to95LowPart349
private theorem mesh93to95LowPart293_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart293 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart294_ok,mesh93to95LowPart349_ok⟩

private def mesh93to95LowPart364 : Tree := centroidTree%
  "7851800863"
private theorem mesh93to95LowPart364_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart364 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart292 : Tree := .split .r mesh93to95LowPart293 mesh93to95LowPart364
private theorem mesh93to95LowPart292_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart292 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart293_ok,mesh93to95LowPart364_ok⟩

private def mesh93to95LowPart365 : Tree := centroidTree%
  "F"
private theorem mesh93to95LowPart365_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart365 ⟨⟨77/256,21/64⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart291 : Tree := .split .r mesh93to95LowPart292 mesh93to95LowPart365
private theorem mesh93to95LowPart291_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart291 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart292_ok,mesh93to95LowPart365_ok⟩

private def mesh93to95LowPart207 : Tree := .split .a mesh93to95LowPart208 mesh93to95LowPart291
private theorem mesh93to95LowPart207_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart207 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart208_ok,mesh93to95LowPart291_ok⟩

private def mesh93to95LowPart139 : Tree := .split .s mesh93to95LowPart140 mesh93to95LowPart207
private theorem mesh93to95LowPart139_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart139 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart140_ok,mesh93to95LowPart207_ok⟩

private def mesh93to95LowPart137 : Tree := .split .a mesh93to95LowPart138 mesh93to95LowPart139
private theorem mesh93to95LowPart137_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart137 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart138_ok,mesh93to95LowPart139_ok⟩

private def mesh93to95LowPart117 : Tree := .split .s mesh93to95LowPart118 mesh93to95LowPart137
private theorem mesh93to95LowPart117_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart117 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart118_ok,mesh93to95LowPart137_ok⟩

private def mesh93to95LowPart371 : Tree := centroidTree%
  "6694172756 6710949822 6744504245 s 6744504186 6727726957 6761281355 a s 33613987 r 6761281384 6778058566 a 33613816 r 6778058596 63297 63279 a 63294 63277 a s 63297 63279 a 63294 63277 a s r"
  "33613731 r a s s a a"
private theorem mesh93to95LowPart371_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart371 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart373 : Tree := centroidTree%
  "6710949939 6727727088 6744504296 6727727067 6761281465 a s 33613473 r s a"
private theorem mesh93to95LowPart373_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart373 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart376 : Tree := centroidTree%
  "6761281444 6761281410 6778058621 s 33613645 r a"
private theorem mesh93to95LowPart376_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart376 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart378 : Tree := centroidTree%
  "63327 63309 a 63324 63307 a s 63327 63309 a 63324 63307 a s r 63322 63305 a 63320 63303 a s 63322 63305 a 63320 63303 a s r s 33613645"
  "r"
private theorem mesh93to95LowPart378_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart378 ⟨⟨357/1024,721/2048⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart379 : Tree := centroidTree%
  "63292 63275 a 63290 63272 a s 63292 63275 a 63290 63272 a s r 63287 63270 a 63285 63268 a s 63287 63270 a 63285 63268 a s r s 33613645"
  "r"
private theorem mesh93to95LowPart379_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart379 ⟨⟨721/2048,91/256⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart377 : Tree := .split .a mesh93to95LowPart378 mesh93to95LowPart379
private theorem mesh93to95LowPart377_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart377 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart378_ok,mesh93to95LowPart379_ok⟩

private def mesh93to95LowPart375 : Tree := .split .a mesh93to95LowPart376 mesh93to95LowPart377
private theorem mesh93to95LowPart375_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart375 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart376_ok,mesh93to95LowPart377_ok⟩

private def mesh93to95LowPart383 : Tree := centroidTree%
  "6778058651 6778058642 63365 a 63380 63363 a s 6778058642 63365 a 63380 63363 a s r s"
private theorem mesh93to95LowPart383_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart383 ⟨⟨175/512,707/2048⟩,⟨0,1/2⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart384 : Tree := centroidTree%
  "63352 63335 a 63350 63333 a s 63352 63335 a 63350 63333 a s r 63348 63330 a 63345 63328 a s 63348 63330 a 63345 63328 a s r s"
private theorem mesh93to95LowPart384_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart384 ⟨⟨707/2048,357/1024⟩,⟨0,1/2⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart382 : Tree := .split .a mesh93to95LowPart383 mesh93to95LowPart384
private theorem mesh93to95LowPart382_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart382 ⟨⟨175/512,357/1024⟩,⟨0,1/2⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart383_ok,mesh93to95LowPart384_ok⟩

private def mesh93to95LowPart385 : Tree := centroidTree%
  "33613473"
private theorem mesh93to95LowPart385_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart385 ⟨⟨175/512,357/1024⟩,⟨1/2,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart381 : Tree := .split .r mesh93to95LowPart382 mesh93to95LowPart385
private theorem mesh93to95LowPart381_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart381 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart382_ok,mesh93to95LowPart385_ok⟩

private def mesh93to95LowPart386 : Tree := centroidTree%
  "63318 63300 a 63315 63298 a s 63318 63300 a 63315 63298 a s r 63313 63296 a 63311 63293 a s 63313 63296 a 63311 63293 a s r s 33613473"
  "r 63287 33613473 r a"
private theorem mesh93to95LowPart386_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart386 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart380 : Tree := .split .a mesh93to95LowPart381 mesh93to95LowPart386
private theorem mesh93to95LowPart380_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart380 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart381_ok,mesh93to95LowPart386_ok⟩

private def mesh93to95LowPart374 : Tree := .split .s mesh93to95LowPart375 mesh93to95LowPart380
private theorem mesh93to95LowPart374_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart374 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart375_ok,mesh93to95LowPart380_ok⟩

private def mesh93to95LowPart372 : Tree := .split .a mesh93to95LowPart373 mesh93to95LowPart374
private theorem mesh93to95LowPart372_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart372 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart373_ok,mesh93to95LowPart374_ok⟩

private def mesh93to95LowPart370 : Tree := .split .s mesh93to95LowPart371 mesh93to95LowPart372
private theorem mesh93to95LowPart370_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart370 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart371_ok,mesh93to95LowPart372_ok⟩

private def mesh93to95LowPart392 : Tree := centroidTree%
  "6778058541 63272 63254 a 63269 63252 a s 63272 63254 a 63269 63252 a s r s 33613987 r"
private theorem mesh93to95LowPart392_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart392 ⟨⟨91/256,735/2048⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart393 : Tree := centroidTree%
  "63242 63224 a 63239 63222 a s 63242 63224 a 63239 63222 a s r 63237 63219 a 63234 63217 a s 63237 63219 a 63234 63217 a s r s 33613987"
  "r"
private theorem mesh93to95LowPart393_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart393 ⟨⟨735/2048,371/1024⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart391 : Tree := .split .a mesh93to95LowPart392 mesh93to95LowPart393
private theorem mesh93to95LowPart391_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart391 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart392_ok,mesh93to95LowPart393_ok⟩

private def mesh93to95LowPart394 : Tree := centroidTree%
  "63207 63190 a 63209 s 63207 63190 a 63209 s r 63207 s 33613987 r 63177 a"
private theorem mesh93to95LowPart394_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart394 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart390 : Tree := .split .a mesh93to95LowPart391 mesh93to95LowPart394
private theorem mesh93to95LowPart390_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart390 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart391_ok,mesh93to95LowPart394_ok⟩

private def mesh93to95LowPart397 : Tree := centroidTree%
  "63267 63249 a 63264 63247 a s 63267 63249 a 63264 63247 a s r 63262 63245 a 63260 63242 a s 63262 63245 a 63260 63242 a s r s 33613816"
  "r"
private theorem mesh93to95LowPart397_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart397 ⟨⟨91/256,735/2048⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart398 : Tree := centroidTree%
  "63232 63215 a 63234 s 63232 63215 a 63234 s r 63232 s 33613816 r"
private theorem mesh93to95LowPart398_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart398 ⟨⟨735/2048,371/1024⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart396 : Tree := .split .a mesh93to95LowPart397 mesh93to95LowPart398
private theorem mesh93to95LowPart396_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart396 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart397_ok,mesh93to95LowPart398_ok⟩

private def mesh93to95LowPart399 : Tree := centroidTree%
  "63202 63167 a 63197 63162 a s 33613816 r"
private theorem mesh93to95LowPart399_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart399 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart395 : Tree := .split .a mesh93to95LowPart396 mesh93to95LowPart399
private theorem mesh93to95LowPart395_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart395 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart396_ok,mesh93to95LowPart399_ok⟩

private def mesh93to95LowPart389 : Tree := .split .s mesh93to95LowPart390 mesh93to95LowPart395
private theorem mesh93to95LowPart389_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart389 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart390_ok,mesh93to95LowPart395_ok⟩

private def mesh93to95LowPart400 : Tree := centroidTree%
  "63142 63107 a 63137 63102 a s 33613987 r 63132 63097 a 63127 63091 a s 33613816 r s 63071 63036 a 63076 s 33613987 r 63071 s a"
private theorem mesh93to95LowPart400_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart400 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart388 : Tree := .split .a mesh93to95LowPart389 mesh93to95LowPart400
private theorem mesh93to95LowPart388_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart388 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart389_ok,mesh93to95LowPart400_ok⟩

private def mesh93to95LowPart402 : Tree := centroidTree%
  "63262 63257 63240 a 63260 s r 63257 s 33613645 r 63253 s 63227 a 63192 63157 a 63187 63152 a s 33613645 r 63182 63147 a 63178 63142 a s 33613473"
  "r s a"
private theorem mesh93to95LowPart402_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart402 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart403 : Tree := centroidTree%
  "63122 63086 a 63126 s 33613645 r 63121 s 63061 a"
private theorem mesh93to95LowPart403_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart403 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart401 : Tree := .split .a mesh93to95LowPart402 mesh93to95LowPart403
private theorem mesh93to95LowPart401_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart401 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart402_ok,mesh93to95LowPart403_ok⟩

private def mesh93to95LowPart387 : Tree := .split .s mesh93to95LowPart388 mesh93to95LowPart401
private theorem mesh93to95LowPart387_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart387 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart388_ok,mesh93to95LowPart401_ok⟩

private def mesh93to95LowPart369 : Tree := .split .a mesh93to95LowPart370 mesh93to95LowPart387
private theorem mesh93to95LowPart369_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart369 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart370_ok,mesh93to95LowPart387_ok⟩

private def mesh93to95LowPart408 : Tree := centroidTree%
  "6744504355 6761281495 6778058706 s 33613301 r 6778058672 63408 63406 s 6794835884 63406 s r s 33613301 r 6778058655 63391 s 33613301 r a a a"
private theorem mesh93to95LowPart408_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart408 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart410 : Tree := centroidTree%
  "6761281554 6761281520 6778058732 6778058730 s 6778058732 6778058730 s r s 33613128 r a"
private theorem mesh93to95LowPart410_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart410 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart411 : Tree := centroidTree%
  "6778058698 63433 6811613125 r s 63421 6794835897 33617002 r 63418 s r 63416 s a 63403 63386 a 63401 63384 a s 63403 63386 a 6845167530 s r 63399 63382 a 63397"
  "63380 a s 6878721959 r s a 33613128 r"
private theorem mesh93to95LowPart411_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart411 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart409 : Tree := .split .a mesh93to95LowPart410 mesh93to95LowPart411
private theorem mesh93to95LowPart409_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart409 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart410_ok,mesh93to95LowPart411_ok⟩

private def mesh93to95LowPart407 : Tree := .split .s mesh93to95LowPart408 mesh93to95LowPart409
private theorem mesh93to95LowPart407_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart407 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart408_ok,mesh93to95LowPart409_ok⟩

private def mesh93to95LowPart415 : Tree := centroidTree%
  "63378 63360 a 63375 63358 a s 63378 63360 a 63375 63358 a s r 63373 63356 a 63371 63354 a s 63373 63356 a 63371 63354 a s r s 33613301"
  "r"
private theorem mesh93to95LowPart415_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart415 ⟨⟨175/512,707/2048⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart416 : Tree := centroidTree%
  "63343 63326 a 63341 63324 a s 63343 63326 a 63341 63324 a s r 63339 63321 a 63341 s 63339 63321 a 63336 63319 a s r s 33613301 r"
private theorem mesh93to95LowPart416_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart416 ⟨⟨707/2048,357/1024⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart414 : Tree := .split .a mesh93to95LowPart415 mesh93to95LowPart416
private theorem mesh93to95LowPart414_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart414 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart415_ok,mesh93to95LowPart416_ok⟩

private def mesh93to95LowPart417 : Tree := centroidTree%
  "63313 63278 a 63308 63273 a s 33613301 r"
private theorem mesh93to95LowPart417_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart417 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart413 : Tree := .split .a mesh93to95LowPart414 mesh93to95LowPart417
private theorem mesh93to95LowPart413_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart413 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart414_ok,mesh93to95LowPart417_ok⟩

private def mesh93to95LowPart418 : Tree := centroidTree%
  "63369 63351 a 63367 63349 a s 6895499145 r 63364 63347 a 63367 s 6929053573 r s 33613128 r 63339 33613128 r a 63304 63269 a 63299 63264 a s 33613128 r"
  "a"
private theorem mesh93to95LowPart418_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart418 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart412 : Tree := .split .s mesh93to95LowPart413 mesh93to95LowPart418
private theorem mesh93to95LowPart412_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart412 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart413_ok,mesh93to95LowPart418_ok⟩

private def mesh93to95LowPart406 : Tree := .split .a mesh93to95LowPart407 mesh93to95LowPart412
private theorem mesh93to95LowPart406_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart406 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart407_ok,mesh93to95LowPart412_ok⟩

private def mesh93to95LowPart422 : Tree := centroidTree%
  "6761281546 6778058760 s 3 6778058724 6794835939 s r 63461 s 63446 a a 6778058754 3 6778058737 63473 63465 a s r 63474 s a 63459 63442 a 63457 63440 a s a"
  "s 6778058762 6811613160 a 6845167630 s r 33612955 r"
private theorem mesh93to95LowPart422_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart422 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart423 : Tree := centroidTree%
  "63429 63412 a 63427 63410 a s 6861944774 r 63425 63408 a 63423 63405 a s 6895499201 r s 63395 63377 a 63392 63375 a s 6912276387 r 63390 63373 a 63392"
  "s 6945830815 r s a 33612955 r"
private theorem mesh93to95LowPart423_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart423 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart421 : Tree := .split .a mesh93to95LowPart422 mesh93to95LowPart423
private theorem mesh93to95LowPart421_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart421 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart422_ok,mesh93to95LowPart423_ok⟩

private def mesh93to95LowPart425 : Tree := centroidTree%
  "3 6794835966 63486 63478 a s r 63487 s 6811613182 r 63485 6845167609 r s 63472 6828390380 r 63468 s a 63455 63438 a 63453 63436 a s 6878722015 r 63451 63434"
  "a 63449 63432 a s 6912276443 r s a 33612781 r"
private theorem mesh93to95LowPart425_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart425 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart426 : Tree := centroidTree%
  "63421 63403 a 63418 63401 a s 6929053629 r 63416 63399 a 63419 s 6979385273 r s 33612781 r 63390 33612781 r a"
private theorem mesh93to95LowPart426_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart426 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart424 : Tree := .split .a mesh93to95LowPart425 mesh93to95LowPart426
private theorem mesh93to95LowPart424_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart424 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart425_ok,mesh93to95LowPart426_ok⟩

private def mesh93to95LowPart420 : Tree := .split .s mesh93to95LowPart421 mesh93to95LowPart424
private theorem mesh93to95LowPart420_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart420 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart421_ok,mesh93to95LowPart424_ok⟩

private def mesh93to95LowPart427 : Tree := centroidTree%
  "63364 63330 a 63360 63325 a s 63356 63321 a 63351 63316 a s s 33612955 r 63295 63260 a 63290 63255 a s 33612955 r 63285 63250 a 63281 63246 a"
  "s 33612781 r s a"
private theorem mesh93to95LowPart427_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart427 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart419 : Tree := .split .a mesh93to95LowPart420 mesh93to95LowPart427
private theorem mesh93to95LowPart419_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart419 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart420_ok,mesh93to95LowPart427_ok⟩

private def mesh93to95LowPart405 : Tree := .split .s mesh93to95LowPart406 mesh93to95LowPart419
private theorem mesh93to95LowPart405_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart405 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart406_ok,mesh93to95LowPart419_ok⟩

private def mesh93to95LowPart429 : Tree := centroidTree%
  "63243 63208 a 63238 63203 a s 33613301 r 63234 63198 a 63229 63194 a s 33613128 r s 63224 63189 a 63229 s 33612955 r 63224 s s 63173 63137 a"
  "63177 s 33613301 r 63172 s 63163 s a"
private theorem mesh93to95LowPart429_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart429 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart430 : Tree := centroidTree%
  "63111 63040 a 63101 63030 a s 63091 63020 a 63081 63009 a s s"
private theorem mesh93to95LowPart430_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart430 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart428 : Tree := .split .a mesh93to95LowPart429 mesh93to95LowPart430
private theorem mesh93to95LowPart428_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart428 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart429_ok,mesh93to95LowPart430_ok⟩

private def mesh93to95LowPart404 : Tree := .split .a mesh93to95LowPart405 mesh93to95LowPart428
private theorem mesh93to95LowPart404_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart404 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart405_ok,mesh93to95LowPart428_ok⟩

private def mesh93to95LowPart368 : Tree := .split .s mesh93to95LowPart369 mesh93to95LowPart404
private theorem mesh93to95LowPart368_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart368 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart369_ok,mesh93to95LowPart404_ok⟩

private def mesh93to95LowPart432 : Tree := centroidTree%
  "63010 62939 a 63000 62928 a s 62989 62917 a 62979 62907 a s s 62968 62896 a 62958 62885 a s 62947 62874 a 62956 s s s 62867 62795 a"
  "62856 62784 a s 62865 s 62843 s a"
private theorem mesh93to95LowPart432_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart432 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart433 : Tree := centroidTree%
  "62743 62597 a 62720 62573 a s 62697 62548 a 62674 62524 a s s"
private theorem mesh93to95LowPart433_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart433 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart431 : Tree := .split .a mesh93to95LowPart432 mesh93to95LowPart433
private theorem mesh93to95LowPart431_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart431 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart432_ok,mesh93to95LowPart433_ok⟩

private def mesh93to95LowPart367 : Tree := .split .a mesh93to95LowPart368 mesh93to95LowPart431
private theorem mesh93to95LowPart367_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart367 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart368_ok,mesh93to95LowPart431_ok⟩

private def mesh93to95LowPart443 : Tree := centroidTree%
  "63481 63464 a 63479 63462 a s 63477 63460 a 63475 63458 a s s 63473 63456 a 63471 63454 a s 63469 63451 a 63471 s s s"
private theorem mesh93to95LowPart443_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart443 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart444 : Tree := centroidTree%
  "63447 63429 a 63445 63427 a s 63442 63425 a 63445 s s 63443 s"
private theorem mesh93to95LowPart444_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart444 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart442 : Tree := .split .a mesh93to95LowPart443 mesh93to95LowPart444
private theorem mesh93to95LowPart442_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart442 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart443_ok,mesh93to95LowPart444_ok⟩

private def mesh93to95LowPart445 : Tree := centroidTree%
  "63416 63382 a 63412 63377 a s 63408 63373 a 63404 63369 a s s"
private theorem mesh93to95LowPart445_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart445 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart441 : Tree := .split .a mesh93to95LowPart442 mesh93to95LowPart445
private theorem mesh93to95LowPart441_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart441 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart442_ok,mesh93to95LowPart445_ok⟩

private def mesh93to95LowPart446 : Tree := centroidTree%
  "7264598034"
private theorem mesh93to95LowPart446_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart446 ⟨⟨21/64,175/512⟩,⟨1/4,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart440 : Tree := .split .r mesh93to95LowPart441 mesh93to95LowPart446
private theorem mesh93to95LowPart440_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart440 ⟨⟨21/64,175/512⟩,⟨0,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart441_ok,mesh93to95LowPart446_ok⟩

private def mesh93to95LowPart447 : Tree := centroidTree%
  "33612607"
private theorem mesh93to95LowPart447_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart447 ⟨⟨21/64,175/512⟩,⟨1/2,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart439 : Tree := .split .r mesh93to95LowPart440 mesh93to95LowPart447
private theorem mesh93to95LowPart439_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart439 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart440_ok,mesh93to95LowPart447_ok⟩

private def mesh93to95LowPart448 : Tree := centroidTree%
  "63347 63312 a 63342 63307 a s 33612607 r 63338 63303 a 63333 63298 a s 33612432 r s 63276 63241 a 63281 s 33612607 r 63276 33612432 r s a"
private theorem mesh93to95LowPart448_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart448 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart438 : Tree := .split .a mesh93to95LowPart439 mesh93to95LowPart448
private theorem mesh93to95LowPart438_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart438 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart439_ok,mesh93to95LowPart448_ok⟩

private def mesh93to95LowPart449 : Tree := centroidTree%
  "63469 63434 a 63465 63430 a s 63461 63426 a 63456 63421 a s s 63399 63364 a 63395 63360 a s 63391 63355 a 63386 63351 a s s a 63338"
  "63267 a 63329 63258 a s a 8455780387 r 33612256 r"
private theorem mesh93to95LowPart449_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart449 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart437 : Tree := .split .s mesh93to95LowPart438 mesh93to95LowPart449
private theorem mesh93to95LowPart437_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart437 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart438_ok,mesh93to95LowPart449_ok⟩

private def mesh93to95LowPart450 : Tree := centroidTree%
  "63215 63143 a 63205 63134 a s 63196 63124 a 63187 63114 a s s 63071 62999 a 63062 62989 a s 63052 62979 a 63042 62968 a s s a"
private theorem mesh93to95LowPart450_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart450 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart436 : Tree := .split .a mesh93to95LowPart437 mesh93to95LowPart450
private theorem mesh93to95LowPart436_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart436 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart437_ok,mesh93to95LowPart450_ok⟩

private def mesh93to95LowPart455 : Tree := centroidTree%
  "63452 63417 a 63448 63413 a s 63444 63409 a 63440 63405 a s s 63436 63400 a 63440 s F s s 63382 63347 a 63387 s 63382 s 63374 s"
  "a"
private theorem mesh93to95LowPart455_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart455 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart456 : Tree := centroidTree%
  "63320 63249 a 63311 63240 a s 63303 63231 a F s s"
private theorem mesh93to95LowPart456_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart456 ⟨⟨175/512,91/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart454 : Tree := .split .a mesh93to95LowPart455 mesh93to95LowPart456
private theorem mesh93to95LowPart454_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart454 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart455_ok,mesh93to95LowPart456_ok⟩

private def mesh93to95LowPart457 : Tree := centroidTree%
  "63177 63105 a 63168 63095 a s F s 63051 a"
private theorem mesh93to95LowPart457_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart457 ⟨⟨91/256,49/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart453 : Tree := .split .a mesh93to95LowPart454 mesh93to95LowPart457
private theorem mesh93to95LowPart453_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart453 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart454_ok,mesh93to95LowPart457_ok⟩

private def mesh93to95LowPart458 : Tree := centroidTree%
  "6509623378"
private theorem mesh93to95LowPart458_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart458 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart452 : Tree := .split .r mesh93to95LowPart453 mesh93to95LowPart458
private theorem mesh93to95LowPart452_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart452 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart453_ok,mesh93to95LowPart458_ok⟩

private def mesh93to95LowPart459 : Tree := centroidTree%
  "33611904"
private theorem mesh93to95LowPart459_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart459 ⟨⟨21/64,49/128⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart451 : Tree := .split .r mesh93to95LowPart452 mesh93to95LowPart459
private theorem mesh93to95LowPart451_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart451 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart452_ok,mesh93to95LowPart459_ok⟩

private def mesh93to95LowPart435 : Tree := .split .s mesh93to95LowPart436 mesh93to95LowPart451
private theorem mesh93to95LowPart435_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart435 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart436_ok,mesh93to95LowPart451_ok⟩

private def mesh93to95LowPart460 : Tree := centroidTree%
  "62946 62799 a 62925 62777 a s 62904 62755 a 62883 62733 a s s 62650 62499 a 62627 62475 a s 62604 62450 a 62580 62426 a s s a"
private theorem mesh93to95LowPart460_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart460 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart434 : Tree := .split .a mesh93to95LowPart435 mesh93to95LowPart460
private theorem mesh93to95LowPart434_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart434 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart435_ok,mesh93to95LowPart460_ok⟩

private def mesh93to95LowPart366 : Tree := .split .s mesh93to95LowPart367 mesh93to95LowPart434
private theorem mesh93to95LowPart366_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart366 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart367_ok,mesh93to95LowPart434_ok⟩

private def mesh93to95LowPart116 : Tree := .split .a mesh93to95LowPart117 mesh93to95LowPart366
private theorem mesh93to95LowPart116_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart116 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart117_ok,mesh93to95LowPart366_ok⟩

private def mesh93to95LowPart10 : Tree := .split .s mesh93to95LowPart11 mesh93to95LowPart116
private theorem mesh93to95LowPart10_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart11_ok,mesh93to95LowPart116_ok⟩

private def mesh93to95LowPart8 : Tree := .split .a mesh93to95LowPart9 mesh93to95LowPart10
private theorem mesh93to95LowPart8_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart9_ok,mesh93to95LowPart10_ok⟩

private def mesh93to95LowPart6 : Tree := .split .s mesh93to95LowPart7 mesh93to95LowPart8
private theorem mesh93to95LowPart6_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart7_ok,mesh93to95LowPart8_ok⟩

private def mesh93to95LowPart465 : Tree := centroidTree%
  "33615206"
private theorem mesh93to95LowPart465_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart465 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart467 : Tree := centroidTree%
  "61614 62027 62434 62231 62333 62367 62296 a s s 62231 62262 s a a s 62027 62150 62007 a 62119 61974 a s s 61821 61896 61751 a s 61862 61717"
  "a 61829 61682 a s s a a s"
private theorem mesh93to95LowPart467_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart467 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart468 : Tree := centroidTree%
  "61614 61642 61497 a 61656 s 61621 s s 61197 61479 s 61403 s a 61197 60987 a 61191 60899 a s 61109 60812 a 61027 60724 a s s a"
private theorem mesh93to95LowPart468_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart468 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart466 : Tree := .split .a mesh93to95LowPart467 mesh93to95LowPart468
private theorem mesh93to95LowPart466_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart466 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart467_ok,mesh93to95LowPart468_ok⟩

private def mesh93to95LowPart464 : Tree := .split .s mesh93to95LowPart465 mesh93to95LowPart466
private theorem mesh93to95LowPart464_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart464 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart465_ok,mesh93to95LowPart466_ok⟩

private def mesh93to95LowPart469 : Tree := centroidTree%
  "33614346 33614779 60774 33614934 a s s 33614346 33614748 33614460 a 60327 s s a 60697 33614835 a 60715 s 60624 s 60224 a s 33614346 59858 s 33614062 s 59527 a"
  "a"
private theorem mesh93to95LowPart469_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart469 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart463 : Tree := .split .a mesh93to95LowPart464 mesh93to95LowPart469
private theorem mesh93to95LowPart463_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart463 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart464_ok,mesh93to95LowPart469_ok⟩

private def mesh93to95LowPart475 : Tree := centroidTree%
  "62536 62586 62615 s s 62609 s 62583 s 62531 s 62565 62459 s a 62494 62424 a 62481 62410 a s 62467 62396 a 62454 62382 a s s 62462 s"
  "62408 s a"
private theorem mesh93to95LowPart475_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart475 ⟨⟨7/16,119/256⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart476 : Tree := centroidTree%
  "62352 62281 a 62361 s 62347 s 62318 s 62262 s 62232 a"
private theorem mesh93to95LowPart476_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart476 ⟨⟨119/256,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart474 : Tree := .split .a mesh93to95LowPart475 mesh93to95LowPart476
private theorem mesh93to95LowPart474_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart474 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart475_ok,mesh93to95LowPart476_ok⟩

private def mesh93to95LowPart477 : Tree := centroidTree%
  "62088 61942 a 62057 61910 a s 62026 61878 a 62043 s s 62013 s 61844 a"
private theorem mesh93to95LowPart477_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart477 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart473 : Tree := .split .a mesh93to95LowPart474 mesh93to95LowPart477
private theorem mesh93to95LowPart473_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart473 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart474_ok,mesh93to95LowPart477_ok⟩

private def mesh93to95LowPart478 : Tree := centroidTree%
  "62450 62300 a 62424 62273 a s 62443 s 62392 s 62195 a 61891 61580 a 61830 61514 a s 61769 61448 a 61808 s s a"
private theorem mesh93to95LowPart478_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart478 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart472 : Tree := .split .s mesh93to95LowPart473 mesh93to95LowPart478
private theorem mesh93to95LowPart472_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart472 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart473_ok,mesh93to95LowPart478_ok⟩

private def mesh93to95LowPart479 : Tree := centroidTree%
  "61549 61249 a 61478 61173 a s 61407 61096 a 61440 s s 61370 s 61054 a"
private theorem mesh93to95LowPart479_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart479 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart471 : Tree := .split .a mesh93to95LowPart472 mesh93to95LowPart479
private theorem mesh93to95LowPart471_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart471 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart472_ok,mesh93to95LowPart479_ok⟩

private def mesh93to95LowPart480 : Tree := centroidTree%
  "60442 33614247 a 60260 33614043 a s 6509620118 s 59429 a"
private theorem mesh93to95LowPart480_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart480 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart470 : Tree := .split .a mesh93to95LowPart471 mesh93to95LowPart480
private theorem mesh93to95LowPart470_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart470 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart471_ok,mesh93to95LowPart480_ok⟩

private def mesh93to95LowPart462 : Tree := .split .s mesh93to95LowPart463 mesh93to95LowPart470
private theorem mesh93to95LowPart462_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart462 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart463_ok,mesh93to95LowPart470_ok⟩

private def mesh93to95LowPart481 : Tree := centroidTree%
  "33615206 61614 6509622238 s 6509621901 a s 33614346 6509620578 s 6509620106 a 6509621175 s a 6509622029 6509620854 a s"
private theorem mesh93to95LowPart481_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart481 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart461 : Tree := .split .r mesh93to95LowPart462 mesh93to95LowPart481
private theorem mesh93to95LowPart461_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart461 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart462_ok,mesh93to95LowPart481_ok⟩

private def mesh93to95LowPart5 : Tree := .split .a mesh93to95LowPart6 mesh93to95LowPart461
private theorem mesh93to95LowPart5_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart6_ok,mesh93to95LowPart461_ok⟩

private def mesh93to95LowPart3 : Tree := .split .s mesh93to95LowPart4 mesh93to95LowPart5
private theorem mesh93to95LowPart3_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart4_ok,mesh93to95LowPart5_ok⟩

private def mesh93to95LowPart483 : Tree := centroidTree%
  "33609677 33611625 33613463 33612557 33612813 s a s 33611625 33612061 33610977 a s a s 33609677 33610794 33609781 a 6509615792 s 6509614673 a s a"
private theorem mesh93to95LowPart483_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart483 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart484 : Tree := centroidTree%
  "33613392 33612817 a 33613118 33612519 a s 58674 s 58069 a 6509617234 a 6509618458 56078 a s 6509615937 a"
private theorem mesh93to95LowPart484_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart484 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart482 : Tree := .split .s mesh93to95LowPart483 mesh93to95LowPart484
private theorem mesh93to95LowPart482_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart482 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart483_ok,mesh93to95LowPart484_ok⟩

private def mesh93to95LowPart2 : Tree := .split .a mesh93to95LowPart3 mesh93to95LowPart482
private theorem mesh93to95LowPart2_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart3_ok,mesh93to95LowPart482_ok⟩

private def mesh93to95LowPart0 : Tree := .split .s mesh93to95LowPart1 mesh93to95LowPart2
private theorem mesh93to95LowPart0_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart1_ok,mesh93to95LowPart2_ok⟩

private def mesh93to95LowPart486 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh93to95LowPart486_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart486 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart487 : Tree := centroidTree%
  "33607600 33608540 s 33607270 s 6509613530 a 33606484 33604798 s 33603112 s 33604794 33601000 s a a 6509611342 33601157 a s 33603091 33601377 a 33600166 s 33599653 33597923 a 33595963 s a"
  "33596205 F a s a"
private theorem mesh93to95LowPart487_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart487 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95LowPart485 : Tree := .split .s mesh93to95LowPart486 mesh93to95LowPart487
private theorem mesh93to95LowPart485_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowPart485 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart486_ok,mesh93to95LowPart487_ok⟩

def mesh93to95LowTree : Tree := .split .a mesh93to95LowPart0 mesh93to95LowPart485
private theorem mesh93to95LowTree_ok : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95LowPart0_ok,mesh93to95LowPart485_ok⟩

theorem mesh93to95Low_accepted : Mesh.accepts markedRegister (1/32) mesh93to95Low mesh93to95LowTree mesh93to95Domain = true := mesh93to95LowTree_ok

def mesh93to95High : Band := ⟨92,94,1063/1000,4529/1000⟩

private def mesh93to95HighPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh93to95HighPart1_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh93to95HighPart4_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart7 : Tree := centroidTree%
  "62434"
private theorem mesh93to95HighPart7_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart9 : Tree := centroidTree%
  "J"
private theorem mesh93to95HighPart9_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart12 : Tree := centroidTree%
  "J J J J J F J 6593509606 a r s 6593509510 r s a a F r s"
private theorem mesh93to95HighPart12_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart14 : Tree := centroidTree%
  "3 J 6660617984 a 6660617984 r s 33611490 r 62837 6861944377 7012939454 s 7012939475 r s 33611490 r 7331706225 8254453190 s 33611490 r a a"
private theorem mesh93to95HighPart14_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart18 : Tree := centroidTree%
  "6593509318 F 3 6610286595 a r s F 6593509493 6660618226 a r F 6627063908 6727727072 a r s s F 6643840914 6727726861 a r F 6694172543 6828390137 a r s F 6761281389"
  "6962607845 a r F 6878721882 7163934417 a r s s a"
private theorem mesh93to95HighPart18_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart18 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart19 : Tree := centroidTree%
  "7231043242 7549810325 s 8036349569 F s s F a"
private theorem mesh93to95HighPart19_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart19 ⟨⟨49/128,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart17 : Tree := .split .a mesh93to95HighPart18 mesh93to95HighPart19
private theorem mesh93to95HighPart17_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart17 ⟨⟨21/64,7/16⟩,⟨0,1/4⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart18_ok,mesh93to95HighPart19_ok⟩

private def mesh93to95HighPart20 : Tree := centroidTree%
  "7163934887 6509623024 a"
private theorem mesh93to95HighPart20_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart20 ⟨⟨21/64,7/16⟩,⟨1/4,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart16 : Tree := .split .r mesh93to95HighPart17 mesh93to95HighPart20
private theorem mesh93to95HighPart16_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart16 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart17_ok,mesh93to95HighPart20_ok⟩

private def mesh93to95HighPart21 : Tree := centroidTree%
  "33611415"
private theorem mesh93to95HighPart21_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart21 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart15 : Tree := .split .r mesh93to95HighPart16 mesh93to95HighPart21
private theorem mesh93to95HighPart15_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart15 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart16_ok,mesh93to95HighPart21_ok⟩

private def mesh93to95HighPart13 : Tree := .split .s mesh93to95HighPart14 mesh93to95HighPart15
private theorem mesh93to95HighPart13_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart14_ok,mesh93to95HighPart15_ok⟩

private def mesh93to95HighPart11 : Tree := .split .a mesh93to95HighPart12 mesh93to95HighPart13
private theorem mesh93to95HighPart11_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart12_ok,mesh93to95HighPart13_ok⟩

private def mesh93to95HighPart26 : Tree := centroidTree%
  "J"
private theorem mesh93to95HighPart26_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart26 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart27 : Tree := centroidTree%
  "J F J 6593509817 a r F 6578043365 6627064236 a r s 63559 r s F 3 6610286806 a r F 6593509704 6660618439 a r s 6660618341 r F 6643841338 6727727288 a"
  "r F 6694172972 6811613353 a r s 6811613251 r s a"
private theorem mesh93to95HighPart27_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart27 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart25 : Tree := .split .a mesh93to95HighPart26 mesh93to95HighPart27
private theorem mesh93to95HighPart25_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart25 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart26_ok,mesh93to95HighPart27_ok⟩

private def mesh93to95HighPart28 : Tree := centroidTree%
  "F"
private theorem mesh93to95HighPart28_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart28 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart24 : Tree := .split .r mesh93to95HighPart25 mesh93to95HighPart28
private theorem mesh93to95HighPart24_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart24 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart25_ok,mesh93to95HighPart28_ok⟩

private def mesh93to95HighPart32 : Tree := centroidTree%
  "J J F J 391507 a r s s F J 915796 a r F J 915814 a r s F 588083 6644693364 a r F 588099 6695025029 a r s s"
  "a"
private theorem mesh93to95HighPart32_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart32 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart33 : Tree := centroidTree%
  "F 6611597817 6660618655 a r F 6645152268 6744504721 a r s F 6710950404 6828390788 a r F 6794836472 F a r s s F 6778059037 6945831065 a r F 6878722319 F a"
  "r s F F F a r F s s a"
private theorem mesh93to95HighPart33_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart33 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart31 : Tree := .split .a mesh93to95HighPart32 mesh93to95HighPart33
private theorem mesh93to95HighPart31_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart31 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart32_ok,mesh93to95HighPart33_ok⟩

private def mesh93to95HighPart34 : Tree := centroidTree%
  "63526 7851800610 a"
private theorem mesh93to95HighPart34_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart34 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart30 : Tree := .split .r mesh93to95HighPart31 mesh93to95HighPart34
private theorem mesh93to95HighPart30_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart30 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart31_ok,mesh93to95HighPart34_ok⟩

private def mesh93to95HighPart35 : Tree := centroidTree%
  "F"
private theorem mesh93to95HighPart35_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart35 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart29 : Tree := .split .r mesh93to95HighPart30 mesh93to95HighPart35
private theorem mesh93to95HighPart29_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart29 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart30_ok,mesh93to95HighPart35_ok⟩

private def mesh93to95HighPart23 : Tree := .split .s mesh93to95HighPart24 mesh93to95HighPart29
private theorem mesh93to95HighPart23_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart23 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart24_ok,mesh93to95HighPart29_ok⟩

private def mesh93to95HighPart39 : Tree := centroidTree%
  "F 6694172756 6811613135 a r F 6761281604 6945830845 a r s F 6878722099 7147157420 a r F 7029717027 F a r s s F 7046494023 F a r F F F a"
  "r s F s a 6509623397 r"
private theorem mesh93to95HighPart39_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart39 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart40 : Tree := centroidTree%
  "F 6509622944 r F 6509622903 r s"
private theorem mesh93to95HighPart40_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart40 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart38 : Tree := .split .a mesh93to95HighPart39 mesh93to95HighPart40
private theorem mesh93to95HighPart38_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart38 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart39_ok,mesh93to95HighPart40_ok⟩

private def mesh93to95HighPart41 : Tree := centroidTree%
  "33611341"
private theorem mesh93to95HighPart41_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart41 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart37 : Tree := .split .r mesh93to95HighPart38 mesh93to95HighPart41
private theorem mesh93to95HighPart37_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart37 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart38_ok,mesh93to95HighPart41_ok⟩

private def mesh93to95HighPart42 : Tree := centroidTree%
  "F F a F s F a 6509623330 6509623297 6509623036 a s 6509622863 6509622748 6509622450 a s a r 56835 r"
private theorem mesh93to95HighPart42_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart42 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart36 : Tree := .split .s mesh93to95HighPart37 mesh93to95HighPart42
private theorem mesh93to95HighPart36_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart36 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart37_ok,mesh93to95HighPart42_ok⟩

private def mesh93to95HighPart22 : Tree := .split .a mesh93to95HighPart23 mesh93to95HighPart36
private theorem mesh93to95HighPart22_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart22 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart23_ok,mesh93to95HighPart36_ok⟩

private def mesh93to95HighPart10 : Tree := .split .s mesh93to95HighPart11 mesh93to95HighPart22
private theorem mesh93to95HighPart10_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart11_ok,mesh93to95HighPart22_ok⟩

private def mesh93to95HighPart8 : Tree := .split .a mesh93to95HighPart9 mesh93to95HighPart10
private theorem mesh93to95HighPart8_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart9_ok,mesh93to95HighPart10_ok⟩

private def mesh93to95HighPart6 : Tree := .split .s mesh93to95HighPart7 mesh93to95HighPart8
private theorem mesh93to95HighPart6_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart7_ok,mesh93to95HighPart8_ok⟩

private def mesh93to95HighPart44 : Tree := centroidTree%
  "33615206 61614 62027 62434 F a 6509622238 r s F 6509621831 r F 6509622086 r s a 33611564 r s 6509621418 6509621178 a 33611638 r 6509621591 6509621018 a 33611564 r s a"
  "s 6509620578 6509620106 a 6509620815 6509619669 a s a"
private theorem mesh93to95HighPart44_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart44 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart47 : Tree := centroidTree%
  "F F a F s 6509622579 r F 6509622027 r F 6509621968 r s a F 6509622480 r F 6509622431 r s F 6509621909 r 6509621849 s a s 33611490 r 6509621452"
  "61054 a 33611490 r 6509621313 60893 a 33611415 r s a"
private theorem mesh93to95HighPart47_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart47 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart48 : Tree := centroidTree%
  "F 6509622381 6509622283 6509622145 6509621832 a s s 6509621790 6509621672 s a 6509621372 6509621239 s a r 6509616713 F 33597979 F 33597882 F s a s a r r"
private theorem mesh93to95HighPart48_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart48 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart46 : Tree := .split .s mesh93to95HighPart47 mesh93to95HighPart48
private theorem mesh93to95HighPart46_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart46 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart47_ok,mesh93to95HighPart48_ok⟩

private def mesh93to95HighPart50 : Tree := centroidTree%
  "6509620854"
private theorem mesh93to95HighPart50_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart50 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart52 : Tree := centroidTree%
  "6509620118 F s F a"
private theorem mesh93to95HighPart52_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart52 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart54 : Tree := centroidTree%
  "33611341"
private theorem mesh93to95HighPart54_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart54 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart56 : Tree := centroidTree%
  "56835"
private theorem mesh93to95HighPart56_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart56 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart58 : Tree := centroidTree%
  "6509616602"
private theorem mesh93to95HighPart58_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart58 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart60 : Tree := centroidTree%
  "33597833"
private theorem mesh93to95HighPart60_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart60 ⟨⟨21/32,7/8⟩,⟨3/4,7/8⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart61 : Tree := centroidTree%
  "F 33586231 F s 33586231 33586197 F s 33586197 F s a s a 33586231 33586197 33586181 F r s 33586197 33586181 F r s a s 33586231 33586197 33586181 F r"
  "s 33586197 33586181 F r s a s a a a"
private theorem mesh93to95HighPart61_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart61 ⟨⟨21/32,7/8⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart59 : Tree := .split .r mesh93to95HighPart60 mesh93to95HighPart61
private theorem mesh93to95HighPart59_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart59 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart60_ok,mesh93to95HighPart61_ok⟩

private def mesh93to95HighPart57 : Tree := .split .r mesh93to95HighPart58 mesh93to95HighPart59
private theorem mesh93to95HighPart57_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart57 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart58_ok,mesh93to95HighPart59_ok⟩

private def mesh93to95HighPart55 : Tree := .split .s mesh93to95HighPart56 mesh93to95HighPart57
private theorem mesh93to95HighPart55_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart55 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart56_ok,mesh93to95HighPart57_ok⟩

private def mesh93to95HighPart53 : Tree := .split .s mesh93to95HighPart54 mesh93to95HighPart55
private theorem mesh93to95HighPart53_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart53 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart54_ok,mesh93to95HighPart55_ok⟩

private def mesh93to95HighPart51 : Tree := .split .r mesh93to95HighPart52 mesh93to95HighPart53
private theorem mesh93to95HighPart51_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart51 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart52_ok,mesh93to95HighPart53_ok⟩

private def mesh93to95HighPart49 : Tree := .split .s mesh93to95HighPart50 mesh93to95HighPart51
private theorem mesh93to95HighPart49_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart49 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart50_ok,mesh93to95HighPart51_ok⟩

private def mesh93to95HighPart45 : Tree := .split .a mesh93to95HighPart46 mesh93to95HighPart49
private theorem mesh93to95HighPart45_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart45 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart46_ok,mesh93to95HighPart49_ok⟩

private def mesh93to95HighPart43 : Tree := .split .s mesh93to95HighPart44 mesh93to95HighPart45
private theorem mesh93to95HighPart43_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart43 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart44_ok,mesh93to95HighPart45_ok⟩

private def mesh93to95HighPart5 : Tree := .split .a mesh93to95HighPart6 mesh93to95HighPart43
private theorem mesh93to95HighPart5_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart6_ok,mesh93to95HighPart43_ok⟩

private def mesh93to95HighPart3 : Tree := .split .s mesh93to95HighPart4 mesh93to95HighPart5
private theorem mesh93to95HighPart3_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart4_ok,mesh93to95HighPart5_ok⟩

private def mesh93to95HighPart63 : Tree := centroidTree%
  "33609677 6509618835 6509618586 a s 6509618835 a"
private theorem mesh93to95HighPart63_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart63 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart66 : Tree := centroidTree%
  "6509620154"
private theorem mesh93to95HighPart66_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart66 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart68 : Tree := centroidTree%
  "6509619289"
private theorem mesh93to95HighPart68_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart68 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart70 : Tree := centroidTree%
  "6509618856"
private theorem mesh93to95HighPart70_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart70 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart72 : Tree := centroidTree%
  "F"
private theorem mesh93to95HighPart72_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart72 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart75 : Tree := centroidTree%
  "6509616639"
private theorem mesh93to95HighPart75_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart75 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart77 : Tree := centroidTree%
  "6509616602 F a"
private theorem mesh93to95HighPart77_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart77 ⟨⟨7/8,35/32⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart79 : Tree := centroidTree%
  "33597833"
private theorem mesh93to95HighPart79_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart79 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart82 : Tree := centroidTree%
  "33586231 33586197 33586181 C r s 33586197 33586181 C r s a s 33586231 33586197 33586181 C r s 33586197 33586181 C r s a s a"
private theorem mesh93to95HighPart82_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart82 ⟨⟨7/8,119/128⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart83 : Tree := centroidTree%
  "33586231 33586197 33586181 C r s 33586197 33586181 C r s a s 33586231 33586197 33586181 C r s 33586197 33586181 C r s a s a"
private theorem mesh93to95HighPart83_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart83 ⟨⟨119/128,63/64⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart81 : Tree := .split .a mesh93to95HighPart82 mesh93to95HighPart83
private theorem mesh93to95HighPart81_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart81 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart82_ok,mesh93to95HighPart83_ok⟩

private def mesh93to95HighPart85 : Tree := centroidTree%
  "33586231 33586197 33586181 C r s 33586197 33586181 C r s a s 33586231 33586197 F C r s 33586197 F C r s a s a"
private theorem mesh93to95HighPart85_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart85 ⟨⟨63/64,133/128⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart86 : Tree := centroidTree%
  "33586231 33586197 F C r s 33586197 F C r s a s 33586231 33586197 F C r s 33586197 F s a s a"
private theorem mesh93to95HighPart86_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart86 ⟨⟨133/128,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart84 : Tree := .split .a mesh93to95HighPart85 mesh93to95HighPart86
private theorem mesh93to95HighPart84_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart84 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart85_ok,mesh93to95HighPart86_ok⟩

private def mesh93to95HighPart80 : Tree := .split .a mesh93to95HighPart81 mesh93to95HighPart84
private theorem mesh93to95HighPart80_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart80 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart81_ok,mesh93to95HighPart84_ok⟩

private def mesh93to95HighPart78 : Tree := .split .r mesh93to95HighPart79 mesh93to95HighPart80
private theorem mesh93to95HighPart78_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart78 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart79_ok,mesh93to95HighPart80_ok⟩

private def mesh93to95HighPart76 : Tree := .split .r mesh93to95HighPart77 mesh93to95HighPart78
private theorem mesh93to95HighPart76_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart76 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart77_ok,mesh93to95HighPart78_ok⟩

private def mesh93to95HighPart74 : Tree := .split .s mesh93to95HighPart75 mesh93to95HighPart76
private theorem mesh93to95HighPart74_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart74 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart75_ok,mesh93to95HighPart76_ok⟩

private def mesh93to95HighPart87 : Tree := centroidTree%
  "6509614196 F 33597833 F 33586197 F s F a r F a s r F 33597833 F s F a r a s 33606902 F s F a a"
private theorem mesh93to95HighPart87_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart87 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart73 : Tree := .split .a mesh93to95HighPart74 mesh93to95HighPart87
private theorem mesh93to95HighPart73_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart73 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart74_ok,mesh93to95HighPart87_ok⟩

private def mesh93to95HighPart71 : Tree := .split .r mesh93to95HighPart72 mesh93to95HighPart73
private theorem mesh93to95HighPart71_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart71 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart72_ok,mesh93to95HighPart73_ok⟩

private def mesh93to95HighPart69 : Tree := .split .s mesh93to95HighPart70 mesh93to95HighPart71
private theorem mesh93to95HighPart69_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart69 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart70_ok,mesh93to95HighPart71_ok⟩

private def mesh93to95HighPart67 : Tree := .split .s mesh93to95HighPart68 mesh93to95HighPart69
private theorem mesh93to95HighPart67_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart67 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart68_ok,mesh93to95HighPart69_ok⟩

private def mesh93to95HighPart65 : Tree := .split .s mesh93to95HighPart66 mesh93to95HighPart67
private theorem mesh93to95HighPart65_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart65 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart66_ok,mesh93to95HighPart67_ok⟩

private def mesh93to95HighPart88 : Tree := centroidTree%
  "6509615937 33607814 33606205 F s F a s 33605033 F s a s"
private theorem mesh93to95HighPart88_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart88 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart64 : Tree := .split .a mesh93to95HighPart65 mesh93to95HighPart88
private theorem mesh93to95HighPart64_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart64 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart65_ok,mesh93to95HighPart88_ok⟩

private def mesh93to95HighPart62 : Tree := .split .s mesh93to95HighPart63 mesh93to95HighPart64
private theorem mesh93to95HighPart62_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart62 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart63_ok,mesh93to95HighPart64_ok⟩

private def mesh93to95HighPart2 : Tree := .split .a mesh93to95HighPart3 mesh93to95HighPart62
private theorem mesh93to95HighPart2_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart3_ok,mesh93to95HighPart62_ok⟩

private def mesh93to95HighPart0 : Tree := .split .s mesh93to95HighPart1 mesh93to95HighPart2
private theorem mesh93to95HighPart0_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart1_ok,mesh93to95HighPart2_ok⟩

private def mesh93to95HighPart90 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh93to95HighPart90_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart90 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart91 : Tree := centroidTree%
  "6509616009 33606484 33604798 s 33603112 s 33604794 33601000 s a a 6509611342 F F a s 33601157 F s a s 33603091 33601377 a 33600166 s 33599653 33597923 a 33595963 s a"
  "F F a s a"
private theorem mesh93to95HighPart91_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart91 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh93to95HighPart89 : Tree := .split .s mesh93to95HighPart90 mesh93to95HighPart91
private theorem mesh93to95HighPart89_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighPart89 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart90_ok,mesh93to95HighPart91_ok⟩

def mesh93to95HighTree : Tree := .split .a mesh93to95HighPart0 mesh93to95HighPart89
private theorem mesh93to95HighTree_ok : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh93to95HighPart0_ok,mesh93to95HighPart89_ok⟩

theorem mesh93to95High_accepted : Mesh.accepts markedRegister (1) mesh93to95High mesh93to95HighTree mesh93to95Domain = true := mesh93to95HighTree_ok

theorem mesh93to95_bound {n : ℕ} (hn : 93 ≤ n) (hN : n ≤ 95) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨93,95,52,7/2,2234/1000⟩
  apply degreeBound_of_atlasWith (Mesh.accepts markedRegister) (Mesh.normalized marked_supports) e
    (.split 5 mesh93to95High mesh93to95HighTree (.low mesh93to95Low mesh93to95LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,mesh93to95High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^5 = 1/32 by norm_num]
  exact mesh93to95Low_accepted

end Borcea.FiniteExclusions.SharpLog
