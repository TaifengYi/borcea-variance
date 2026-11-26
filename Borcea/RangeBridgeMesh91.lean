import Borcea.SeventeenMeshPhysical
import Borcea.SeventeenFineOffsets

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover FiniteCells

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def mesh91to92Domain : Cell := ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

def mesh91to92Low : Band := ⟨90,91,2198/1000,4510/1000⟩

private def mesh91to92LowPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh91to92LowPart1_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh91to92LowPart4_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart7 : Tree := centroidTree%
  "62434"
private theorem mesh91to92LowPart7_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart9 : Tree := centroidTree%
  "J"
private theorem mesh91to92LowPart9_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart12 : Tree := centroidTree%
  "3"
private theorem mesh91to92LowPart12_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart15 : Tree := centroidTree%
  "3 J 63037 6593509120 6643840768 a s a s"
private theorem mesh91to92LowPart15_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart15 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart18 : Tree := centroidTree%
  "62837"
private theorem mesh91to92LowPart18_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart18 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart20 : Tree := centroidTree%
  "62636"
private theorem mesh91to92LowPart20_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart20 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart23 : Tree := centroidTree%
  "62737"
private theorem mesh91to92LowPart23_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart23 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart25 : Tree := centroidTree%
  "62787 6744503665 6778058085 a s 33616114 r"
private theorem mesh91to92LowPart25_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart25 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart28 : Tree := centroidTree%
  "62762 6761280831 6794835246 a s 6778058045 62767 a 6794835258 62764 a s s 62756 62738 a 62753 62735 a s 62750 62732 a 62747 62729 a s s a"
private theorem mesh91to92LowPart28_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart28 ⟨⟨427/1024,217/512⟩,⟨0,1/4⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart29 : Tree := centroidTree%
  "62762 6761280831 6794835246 a s 6794835232 62738 a 62753 62735 a s a 6778058045 62767 a 6794835258 62764 a s 62750 62732 a 62747 62729 a s a s"
private theorem mesh91to92LowPart29_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart29 ⟨⟨427/1024,217/512⟩,⟨1/4,1/2⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart27 : Tree := .split .r mesh91to92LowPart28 mesh91to92LowPart29
private theorem mesh91to92LowPart27_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart27 ⟨⟨427/1024,217/512⟩,⟨0,1/2⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart28_ok,mesh91to92LowPart29_ok⟩

private def mesh91to92LowPart30 : Tree := centroidTree%
  "33616114"
private theorem mesh91to92LowPart30_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart30 ⟨⟨427/1024,217/512⟩,⟨1/2,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart26 : Tree := .split .r mesh91to92LowPart27 mesh91to92LowPart30
private theorem mesh91to92LowPart26_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart26 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart27_ok,mesh91to92LowPart30_ok⟩

private def mesh91to92LowPart24 : Tree := .split .a mesh91to92LowPart25 mesh91to92LowPart26
private theorem mesh91to92LowPart24_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart24 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart25_ok,mesh91to92LowPart26_ok⟩

private def mesh91to92LowPart22 : Tree := .split .s mesh91to92LowPart23 mesh91to92LowPart24
private theorem mesh91to92LowPart22_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart22 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart23_ok,mesh91to92LowPart24_ok⟩

private def mesh91to92LowPart33 : Tree := centroidTree%
  "62687 62712 62724 62706 a s 62712 62724 62706 a s r s 62687 62692 62674 a 62689 62671 a s 62692 62674 a 62689 62671 a s r s a 33616277"
  "r"
private theorem mesh91to92LowPart33_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart33 ⟨⟨217/512,441/1024⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart34 : Tree := centroidTree%
  "62662 62665 s 62662 62665 s r 62662 s 33616277 r 62633 a"
private theorem mesh91to92LowPart34_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart34 ⟨⟨441/1024,7/16⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart32 : Tree := .split .a mesh91to92LowPart33 mesh91to92LowPart34
private theorem mesh91to92LowPart32_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart32 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart33_ok,mesh91to92LowPart34_ok⟩

private def mesh91to92LowPart35 : Tree := centroidTree%
  "62721 62703 a 62718 62700 a s 62721 62703 a 62718 62700 a s r 62715 62697 a 62717 s 62715 62697 a 62717 s r s 33616114 r 62691 a 62656"
  "62621 a 62649 62614 a s 33616114 r a"
private theorem mesh91to92LowPart35_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart35 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart31 : Tree := .split .s mesh91to92LowPart32 mesh91to92LowPart35
private theorem mesh91to92LowPart31_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart31 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart32_ok,mesh91to92LowPart35_ok⟩

private def mesh91to92LowPart21 : Tree := .split .a mesh91to92LowPart22 mesh91to92LowPart31
private theorem mesh91to92LowPart21_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart21 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart22_ok,mesh91to92LowPart31_ok⟩

private def mesh91to92LowPart19 : Tree := .split .s mesh91to92LowPart20 mesh91to92LowPart21
private theorem mesh91to92LowPart19_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart19 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart20_ok,mesh91to92LowPart21_ok⟩

private def mesh91to92LowPart17 : Tree := .split .a mesh91to92LowPart18 mesh91to92LowPart19
private theorem mesh91to92LowPart17_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart17 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart18_ok,mesh91to92LowPart19_ok⟩

private def mesh91to92LowPart38 : Tree := centroidTree%
  "6660617785 6694172117 6744503761 a 6710949386 6761280955 6761280921 6778058131 6778058123 62845 a s 6778058131 6778058123 62845 a s r s 33615787 r a a s a"
private theorem mesh91to92LowPart38_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart38 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart40 : Tree := centroidTree%
  "6694172314 6677395069 6727726649 a s"
private theorem mesh91to92LowPart40_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart40 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart42 : Tree := centroidTree%
  "6744503807 6761281017 s 33615623 r 6778058160 6761280933 62872 a 62886 62869 a s 6761280933 62872 a 62886 62869 a s r s 62860 6794835336 62857 s r 62854 s 62842 a a"
  "33615623 r a"
private theorem mesh91to92LowPart42_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart42 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart44 : Tree := centroidTree%
  "6744503786 6778058183 a 6778058212 6778058173 62895 a 62910 62892 a s 6778058173 62895 a 62910 62892 a s r a s 33615459 r"
private theorem mesh91to92LowPart44_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart44 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart46 : Tree := centroidTree%
  "62883 62866 a 62880 62863 a s 62883 62866 a 62880 62863 a s r 62878 62860 a 62875 62857 a s 62878 62860 a 62875 62857 a s r s 33615459"
  "r"
private theorem mesh91to92LowPart46_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart46 ⟨⟨413/1024,833/2048⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart47 : Tree := centroidTree%
  "62848 62831 a 62845 62828 a s 62848 62831 a 62845 62828 a s r 62847 62845 s 62842 62825 a 62845 s r s 33615459 r"
private theorem mesh91to92LowPart47_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart47 ⟨⟨833/2048,105/256⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart45 : Tree := .split .a mesh91to92LowPart46 mesh91to92LowPart47
private theorem mesh91to92LowPart45_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart45 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart46_ok,mesh91to92LowPart47_ok⟩

private def mesh91to92LowPart43 : Tree := .split .a mesh91to92LowPart44 mesh91to92LowPart45
private theorem mesh91to92LowPart43_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart43 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart44_ok,mesh91to92LowPart45_ok⟩

private def mesh91to92LowPart41 : Tree := .split .s mesh91to92LowPart42 mesh91to92LowPart43
private theorem mesh91to92LowPart41_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart41 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart42_ok,mesh91to92LowPart43_ok⟩

private def mesh91to92LowPart39 : Tree := .split .a mesh91to92LowPart40 mesh91to92LowPart41
private theorem mesh91to92LowPart39_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart39 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart40_ok,mesh91to92LowPart41_ok⟩

private def mesh91to92LowPart37 : Tree := .split .s mesh91to92LowPart38 mesh91to92LowPart39
private theorem mesh91to92LowPart37_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart37 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart38_ok,mesh91to92LowPart39_ok⟩

private def mesh91to92LowPart52 : Tree := centroidTree%
  "6761280897 6778058079 6778058071 62793 a s 6778058079 6778058071 62793 a s r a 6778058108 6794835284 62790 a 6794835284 62790 a r 62805 62787 a 62805 62787 a r s a s 33615951"
  "r"
private theorem mesh91to92LowPart52_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart52 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart54 : Tree := centroidTree%
  "62779 62761 a 62776 62758 a s 62779 62761 a 62776 62758 a s r 62773 62755 a 62770 62752 a s 62773 62755 a 62770 62752 a s r s 33615951"
  "r"
private theorem mesh91to92LowPart54_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart54 ⟨⟨427/1024,861/2048⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart55 : Tree := centroidTree%
  "62744 62726 a 62741 62723 a s 62744 62726 a 62741 62723 a s r 62743 62737 62720 a 62740 s r s 33615951 r"
private theorem mesh91to92LowPart55_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart55 ⟨⟨861/2048,217/512⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart53 : Tree := .split .a mesh91to92LowPart54 mesh91to92LowPart55
private theorem mesh91to92LowPart53_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart53 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart54_ok,mesh91to92LowPart55_ok⟩

private def mesh91to92LowPart51 : Tree := .split .a mesh91to92LowPart52 mesh91to92LowPart53
private theorem mesh91to92LowPart51_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart51 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart52_ok,mesh91to92LowPart53_ok⟩

private def mesh91to92LowPart58 : Tree := centroidTree%
  "6778058097 62819 a 62834 62816 a s 6778058097 62819 a 6778058094 62816 a s r 33615787 r 62831 62813 a 62828 62810 a s 62831 62813 a 62828 62810 a s r"
  "33615705 r s"
private theorem mesh91to92LowPart58_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart58 ⟨⟨105/256,847/2048⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart59 : Tree := centroidTree%
  "62802 62784 a 62799 62781 a s 62802 62784 a 62799 62781 a s r 62796 62778 a 62793 62775 a s 62796 62778 a 62793 62775 a s r s 33615787"
  "r"
private theorem mesh91to92LowPart59_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart59 ⟨⟨847/2048,427/1024⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart57 : Tree := .split .a mesh91to92LowPart58 mesh91to92LowPart59
private theorem mesh91to92LowPart57_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart57 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart58_ok,mesh91to92LowPart59_ok⟩

private def mesh91to92LowPart60 : Tree := centroidTree%
  "62767 62749 a 62764 62746 a s 62767 62749 a 62764 62746 a s r 62766 s 33615787 r 62737 a"
private theorem mesh91to92LowPart60_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart60 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart56 : Tree := .split .a mesh91to92LowPart57 mesh91to92LowPart60
private theorem mesh91to92LowPart56_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart56 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart57_ok,mesh91to92LowPart60_ok⟩

private def mesh91to92LowPart50 : Tree := .split .s mesh91to92LowPart51 mesh91to92LowPart56
private theorem mesh91to92LowPart50_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart50 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart51_ok,mesh91to92LowPart56_ok⟩

private def mesh91to92LowPart61 : Tree := centroidTree%
  "62714 62678 a 62707 62672 a s 33615951 r 62701 62666 a 62695 62660 a s 33615787 r s 62643 62608 a 62637 62601 a s 33615951 r 62630 62595 a 62635"
  "s 33615787 r s a"
private theorem mesh91to92LowPart61_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart61 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart49 : Tree := .split .a mesh91to92LowPart50 mesh91to92LowPart61
private theorem mesh91to92LowPart49_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart49 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart50_ok,mesh91to92LowPart61_ok⟩

private def mesh91to92LowPart65 : Tree := centroidTree%
  "62825 62807 a 62822 62804 a s 62825 62807 a 62822 62804 a s r 62819 62801 a 62816 62798 a s 62819 62801 a 62816 62798 a s r s 33615623"
  "r 62818 s"
private theorem mesh91to92LowPart65_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart65 ⟨⟨105/256,847/2048⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart66 : Tree := centroidTree%
  "62790 62772 a 62792 s 62790 62772 a 62792 s r 62789 s 33615623 r 62783 s"
private theorem mesh91to92LowPart66_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart66 ⟨⟨847/2048,427/1024⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart64 : Tree := .split .a mesh91to92LowPart65 mesh91to92LowPart66
private theorem mesh91to92LowPart64_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart64 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart65_ok,mesh91to92LowPart66_ok⟩

private def mesh91to92LowPart67 : Tree := centroidTree%
  "62760 62724 a 62754 62718 a s 33615623 r 62748 62712 a 62741 62706 a s 33615459 r s"
private theorem mesh91to92LowPart67_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart67 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart63 : Tree := .split .a mesh91to92LowPart64 mesh91to92LowPart67
private theorem mesh91to92LowPart63_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart63 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart64_ok,mesh91to92LowPart67_ok⟩

private def mesh91to92LowPart68 : Tree := centroidTree%
  "62689 62653 a 62683 62647 a s 33615623 r 62687 s 62628 a"
private theorem mesh91to92LowPart68_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart68 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart62 : Tree := .split .a mesh91to92LowPart63 mesh91to92LowPart68
private theorem mesh91to92LowPart62_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart62 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart63_ok,mesh91to92LowPart68_ok⟩

private def mesh91to92LowPart48 : Tree := .split .s mesh91to92LowPart49 mesh91to92LowPart62
private theorem mesh91to92LowPart48_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart48 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart49_ok,mesh91to92LowPart62_ok⟩

private def mesh91to92LowPart36 : Tree := .split .a mesh91to92LowPart37 mesh91to92LowPart48
private theorem mesh91to92LowPart36_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart36 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart37_ok,mesh91to92LowPart48_ok⟩

private def mesh91to92LowPart16 : Tree := .split .s mesh91to92LowPart17 mesh91to92LowPart36
private theorem mesh91to92LowPart16_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart16 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart17_ok,mesh91to92LowPart36_ok⟩

private def mesh91to92LowPart14 : Tree := .split .a mesh91to92LowPart15 mesh91to92LowPart16
private theorem mesh91to92LowPart14_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart15_ok,mesh91to92LowPart16_ok⟩

private def mesh91to92LowPart71 : Tree := centroidTree%
  "3 J 6593509379 a s 6610286482 6694172429 a 6660618111 6710949607 6727726755 6744503960 6761281171 s 33614796 r s a a s a"
private theorem mesh91to92LowPart71_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart71 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart73 : Tree := centroidTree%
  "6593509493 6643841010 a 6610286692 6694172640 a s"
private theorem mesh91to92LowPart73_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart73 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart76 : Tree := centroidTree%
  "6694172525 6677395282 6727726862 a s"
private theorem mesh91to92LowPart76_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart76 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart78 : Tree := centroidTree%
  "6744504019 6778058373 6778058338 63070 63053 a s 6778058338 6778058330 63053 a s r 63068 63050 a 63065 63048 a s 63068 63050 a 63065 63048 a s r s a 33614630 r"
  "a"
private theorem mesh91to92LowPart78_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart78 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart80 : Tree := centroidTree%
  "6761281225 6761281211 6778058392 6778058385 63107 a s 6778058392 6778058385 63107 a s r a s 33614462 r"
private theorem mesh91to92LowPart80_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart80 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart82 : Tree := centroidTree%
  "6778058358 63080 a 63095 63078 a s 6778058358 63080 a 63095 63078 a s r 33614462 r 63092 63075 a 63090 63072 a s 63092 63075 a 63090 63072 a s r"
  "33614379 r s"
private theorem mesh91to92LowPart82_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart82 ⟨⟨385/1024,777/2048⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart83 : Tree := centroidTree%
  "63063 63045 a 63060 63042 a s 63063 63045 a 63060 63042 a s r 63057 63040 a 63055 63037 a s 63057 63040 a 63055 63037 a s r s 33614462"
  "r"
private theorem mesh91to92LowPart83_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart83 ⟨⟨777/2048,49/128⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart81 : Tree := .split .a mesh91to92LowPart82 mesh91to92LowPart83
private theorem mesh91to92LowPart81_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart81 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart82_ok,mesh91to92LowPart83_ok⟩

private def mesh91to92LowPart79 : Tree := .split .a mesh91to92LowPart80 mesh91to92LowPart81
private theorem mesh91to92LowPart79_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart79 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart80_ok,mesh91to92LowPart81_ok⟩

private def mesh91to92LowPart77 : Tree := .split .s mesh91to92LowPart78 mesh91to92LowPart79
private theorem mesh91to92LowPart77_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart77 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart78_ok,mesh91to92LowPart79_ok⟩

private def mesh91to92LowPart75 : Tree := .split .a mesh91to92LowPart76 mesh91to92LowPart77
private theorem mesh91to92LowPart75_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart75 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart76_ok,mesh91to92LowPart77_ok⟩

private def mesh91to92LowPart85 : Tree := centroidTree%
  "6744504136 6744504068 6761281279 s 33614295 r 6761281265 6778058447 6778058439 63162 a s 6778058447 6778058439 63162 a s r a 6778058476 6794835653 63160 a 6794835653 63160 a r 63175 63157 a 63175 63157"
  "a r s a s 33614127 r s a"
private theorem mesh91to92LowPart85_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart85 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart90 : Tree := centroidTree%
  "6778058422 6778058412 63135 a 6778058410 63132 a s 6778058412 63135 a 6778058410 63132 a s r s"
private theorem mesh91to92LowPart90_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart90 ⟨⟨189/512,763/2048⟩,⟨0,1/2⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart91 : Tree := centroidTree%
  "63122 63105 a 63120 63102 a s 63122 63105 a 63120 63102 a s r 63117 63100 a 63115 63097 a s 63117 63100 a 63115 63097 a s r s"
private theorem mesh91to92LowPart91_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart91 ⟨⟨763/2048,385/1024⟩,⟨0,1/2⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart89 : Tree := .split .a mesh91to92LowPart90 mesh91to92LowPart91
private theorem mesh91to92LowPart89_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart89 ⟨⟨189/512,385/1024⟩,⟨0,1/2⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart90_ok,mesh91to92LowPart91_ok⟩

private def mesh91to92LowPart92 : Tree := centroidTree%
  "33614295"
private theorem mesh91to92LowPart92_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart92 ⟨⟨189/512,385/1024⟩,⟨1/2,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart88 : Tree := .split .r mesh91to92LowPart89 mesh91to92LowPart92
private theorem mesh91to92LowPart88_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart88 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart89_ok,mesh91to92LowPart92_ok⟩

private def mesh91to92LowPart94 : Tree := centroidTree%
  "63087 63070 a 63085 63067 a s 63087 63070 a 63085 63067 a s r 63082 63065 a 63080 63062 a s 63082 63065 a 63080 63062 a s r s 33614295"
  "r"
private theorem mesh91to92LowPart94_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart94 ⟨⟨385/1024,777/2048⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart95 : Tree := centroidTree%
  "63052 63035 a 63054 s 63052 63035 a 63054 s r 63052 s 33614295 r"
private theorem mesh91to92LowPart95_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart95 ⟨⟨777/2048,49/128⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart93 : Tree := .split .a mesh91to92LowPart94 mesh91to92LowPart95
private theorem mesh91to92LowPart93_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart93 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart94_ok,mesh91to92LowPart95_ok⟩

private def mesh91to92LowPart87 : Tree := .split .a mesh91to92LowPart88 mesh91to92LowPart93
private theorem mesh91to92LowPart87_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart87 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart88_ok,mesh91to92LowPart93_ok⟩

private def mesh91to92LowPart98 : Tree := centroidTree%
  "63147 63130 a 63145 63127 a s 63147 63130 a 63145 63127 a s r 63142 63125 a 63140 63122 a s 63142 63125 a 63140 63122 a s r s 33614127"
  "r"
private theorem mesh91to92LowPart98_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart98 ⟨⟨189/512,763/2048⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart99 : Tree := centroidTree%
  "63112 63095 a 63110 63092 a s 63112 63095 a 63110 63092 a s r 63107 63089 a 63109 s 63107 63089 a 63109 s r s 33614127 r"
private theorem mesh91to92LowPart99_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart99 ⟨⟨763/2048,385/1024⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart97 : Tree := .split .a mesh91to92LowPart98 mesh91to92LowPart99
private theorem mesh91to92LowPart97_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart97 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart98_ok,mesh91to92LowPart99_ok⟩

private def mesh91to92LowPart100 : Tree := centroidTree%
  "63082 63047 a 63077 63041 a s 33614127 r"
private theorem mesh91to92LowPart100_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart100 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart96 : Tree := .split .a mesh91to92LowPart97 mesh91to92LowPart100
private theorem mesh91to92LowPart96_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart96 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart97_ok,mesh91to92LowPart100_ok⟩

private def mesh91to92LowPart86 : Tree := .split .s mesh91to92LowPart87 mesh91to92LowPart96
private theorem mesh91to92LowPart86_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart86 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart87_ok,mesh91to92LowPart96_ok⟩

private def mesh91to92LowPart84 : Tree := .split .a mesh91to92LowPart85 mesh91to92LowPart86
private theorem mesh91to92LowPart84_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart84 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart85_ok,mesh91to92LowPart86_ok⟩

private def mesh91to92LowPart74 : Tree := .split .s mesh91to92LowPart75 mesh91to92LowPart84
private theorem mesh91to92LowPart74_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart74 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart75_ok,mesh91to92LowPart84_ok⟩

private def mesh91to92LowPart72 : Tree := .split .a mesh91to92LowPart73 mesh91to92LowPart74
private theorem mesh91to92LowPart72_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart72 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart73_ok,mesh91to92LowPart74_ok⟩

private def mesh91to92LowPart70 : Tree := .split .s mesh91to92LowPart71 mesh91to92LowPart72
private theorem mesh91to92LowPart70_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart70 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart71_ok,mesh91to92LowPart72_ok⟩

private def mesh91to92LowPart106 : Tree := centroidTree%
  "6744503923"
private theorem mesh91to92LowPart106_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart106 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart108 : Tree := centroidTree%
  "6761281070 6744503839 6778058236 a s 33615294 r"
private theorem mesh91to92LowPart108_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart108 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart111 : Tree := centroidTree%
  "6761281049 6778058260 6778058252 62975 a s 6778058260 6778058252 62975 a s r s"
private theorem mesh91to92LowPart111_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart111 ⟨⟨399/1024,805/2048⟩,⟨0,1/2⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart112 : Tree := centroidTree%
  "6778058226 62948 a 62963 62945 a s 6778058226 62948 a 62963 62945 a s r 62960 62943 a 62957 62940 a s 62960 62943 a 62957 62940 a s r s"
private theorem mesh91to92LowPart112_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart112 ⟨⟨805/2048,203/512⟩,⟨0,1/2⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart110 : Tree := .split .a mesh91to92LowPart111 mesh91to92LowPart112
private theorem mesh91to92LowPart110_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart110 ⟨⟨399/1024,203/512⟩,⟨0,1/2⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart111_ok,mesh91to92LowPart112_ok⟩

private def mesh91to92LowPart113 : Tree := centroidTree%
  "33615128"
private theorem mesh91to92LowPart113_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart113 ⟨⟨399/1024,203/512⟩,⟨1/2,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart109 : Tree := .split .r mesh91to92LowPart110 mesh91to92LowPart113
private theorem mesh91to92LowPart109_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart109 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart110_ok,mesh91to92LowPart113_ok⟩

private def mesh91to92LowPart107 : Tree := .split .s mesh91to92LowPart108 mesh91to92LowPart109
private theorem mesh91to92LowPart107_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart107 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart108_ok,mesh91to92LowPart109_ok⟩

private def mesh91to92LowPart105 : Tree := .split .a mesh91to92LowPart106 mesh91to92LowPart107
private theorem mesh91to92LowPart105_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart105 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart106_ok,mesh91to92LowPart107_ok⟩

private def mesh91to92LowPart117 : Tree := centroidTree%
  "6778058207 6778058199 62922 a s 6778058207 6778058199 62922 a s r 33615294 r 62936 62919 a 62933 62916 a s 62936 62919 a 62933 62916 a s r 33615211 r s"
private theorem mesh91to92LowPart117_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart117 ⟨⟨203/512,819/2048⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart118 : Tree := centroidTree%
  "62907 62889 a 62904 62886 a s 62907 62889 a 62904 62886 a s r 62901 62884 a 62898 62881 a s 62901 62884 a 62898 62881 a s r s 33615294"
  "r"
private theorem mesh91to92LowPart118_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart118 ⟨⟨819/2048,413/1024⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart116 : Tree := .split .a mesh91to92LowPart117 mesh91to92LowPart118
private theorem mesh91to92LowPart116_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart116 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart117_ok,mesh91to92LowPart118_ok⟩

private def mesh91to92LowPart119 : Tree := centroidTree%
  "62872 62854 a 62869 62851 a s 62872 62854 a 62869 62851 a s r 62871 s 33615294 r 62842 a"
private theorem mesh91to92LowPart119_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart119 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart115 : Tree := .split .a mesh91to92LowPart116 mesh91to92LowPart119
private theorem mesh91to92LowPart115_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart115 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart116_ok,mesh91to92LowPart119_ok⟩

private def mesh91to92LowPart122 : Tree := centroidTree%
  "62931 62913 a 62928 62910 a s 62931 62913 a 62928 62910 a s r 62925 62907 a 62922 62905 a s 62925 62907 a 62922 62905 a s r s 33615128"
  "r"
private theorem mesh91to92LowPart122_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart122 ⟨⟨203/512,819/2048⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart123 : Tree := centroidTree%
  "62896 62878 a 62898 s 62896 62878 a 62898 s r 62895 s 33615128 r"
private theorem mesh91to92LowPart123_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart123 ⟨⟨819/2048,413/1024⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart121 : Tree := .split .a mesh91to92LowPart122 mesh91to92LowPart123
private theorem mesh91to92LowPart121_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart121 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart122_ok,mesh91to92LowPart123_ok⟩

private def mesh91to92LowPart124 : Tree := centroidTree%
  "62865 62830 a 62860 62824 a s 33615128 r"
private theorem mesh91to92LowPart124_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart124 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart120 : Tree := .split .a mesh91to92LowPart121 mesh91to92LowPart124
private theorem mesh91to92LowPart120_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart120 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart121_ok,mesh91to92LowPart124_ok⟩

private def mesh91to92LowPart114 : Tree := .split .s mesh91to92LowPart115 mesh91to92LowPart120
private theorem mesh91to92LowPart114_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart114 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart115_ok,mesh91to92LowPart120_ok⟩

private def mesh91to92LowPart104 : Tree := .split .a mesh91to92LowPart105 mesh91to92LowPart114
private theorem mesh91to92LowPart104_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart104 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart105_ok,mesh91to92LowPart114_ok⟩

private def mesh91to92LowPart128 : Tree := centroidTree%
  "6744503892 6778058289 a 6761281103 6778058284 63016 62999 a s 6778058284 63016 62999 a s r a s 33614963 r"
private theorem mesh91to92LowPart128_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart128 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart130 : Tree := centroidTree%
  "62990 62972 a 62987 62969 a s 62990 62972 a 62987 62969 a s r 62984 62967 a 62981 62964 a s 62984 62967 a 62981 62964 a s r s 33614963"
  "r"
private theorem mesh91to92LowPart130_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart130 ⟨⟨399/1024,805/2048⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart131 : Tree := centroidTree%
  "62955 62937 a 62952 62934 a s 62955 62937 a 62952 62934 a s r 62949 62931 a 62951 s 62949 62931 a 62951 s r s 33614963 r"
private theorem mesh91to92LowPart131_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart131 ⟨⟨805/2048,203/512⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart129 : Tree := .split .a mesh91to92LowPart130 mesh91to92LowPart131
private theorem mesh91to92LowPart129_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart129 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart130_ok,mesh91to92LowPart131_ok⟩

private def mesh91to92LowPart127 : Tree := .split .a mesh91to92LowPart128 mesh91to92LowPart129
private theorem mesh91to92LowPart127_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart127 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart128_ok,mesh91to92LowPart129_ok⟩

private def mesh91to92LowPart134 : Tree := centroidTree%
  "6778058314 6761281090 63029 a s 6778058314 6761281090 63029 a s r 33614796 r 63043 63026 a 63041 63023 a s 63043 63026 a 63041 63023 a s r 33614713 r s"
private theorem mesh91to92LowPart134_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart134 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart135 : Tree := centroidTree%
  "63014 62996 a 63011 62994 a s 63014 62996 a 63011 62994 a s r 63008 62991 a 63006 62988 a s 63008 62991 a 63006 62988 a s r s 33614796"
  "r"
private theorem mesh91to92LowPart135_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart135 ⟨⟨791/2048,399/1024⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart133 : Tree := .split .a mesh91to92LowPart134 mesh91to92LowPart135
private theorem mesh91to92LowPart133_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart133 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart134_ok,mesh91to92LowPart135_ok⟩

private def mesh91to92LowPart136 : Tree := centroidTree%
  "62979 62961 a 62976 62958 a s 62979 62961 a 62976 62958 a s r 62973 62956 a 62975 s 62973 62956 a 62975 s r s 33614796 r 62948 a"
private theorem mesh91to92LowPart136_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart136 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart132 : Tree := .split .a mesh91to92LowPart133 mesh91to92LowPart136
private theorem mesh91to92LowPart132_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart132 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart133_ok,mesh91to92LowPart136_ok⟩

private def mesh91to92LowPart126 : Tree := .split .s mesh91to92LowPart127 mesh91to92LowPart132
private theorem mesh91to92LowPart126_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart126 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart127_ok,mesh91to92LowPart132_ok⟩

private def mesh91to92LowPart137 : Tree := centroidTree%
  "62924 62889 a 62919 62884 a s 33614963 r 62913 62878 a 62908 62872 a s 33614796 r s 62854 62818 a 62848 62813 a s 33614963 r 62842 62807 a 62837"
  "62801 a s 33614796 r s a"
private theorem mesh91to92LowPart137_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart137 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart125 : Tree := .split .a mesh91to92LowPart126 mesh91to92LowPart137
private theorem mesh91to92LowPart125_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart125 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart126_ok,mesh91to92LowPart137_ok⟩

private def mesh91to92LowPart103 : Tree := .split .s mesh91to92LowPart104 mesh91to92LowPart125
private theorem mesh91to92LowPart103_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart103 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart104_ok,mesh91to92LowPart125_ok⟩

private def mesh91to92LowPart139 : Tree := centroidTree%
  "62806 62771 a 62800 62765 a s 33615294 r 62795 62759 a 62789 62753 a s 33615128 r s 62793 s 62735 62700 a 62740 s 33615294 r 62734 s 62722 s"
  "a"
private theorem mesh91to92LowPart139_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart139 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart140 : Tree := centroidTree%
  "62675 62603 a 62662 62590 a s 62650 62578 a 62638 62565 a s s"
private theorem mesh91to92LowPart140_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart140 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart138 : Tree := .split .a mesh91to92LowPart139 mesh91to92LowPart140
private theorem mesh91to92LowPart138_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart138 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart139_ok,mesh91to92LowPart140_ok⟩

private def mesh91to92LowPart102 : Tree := .split .a mesh91to92LowPart103 mesh91to92LowPart138
private theorem mesh91to92LowPart102_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart102 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart103_ok,mesh91to92LowPart138_ok⟩

private def mesh91to92LowPart147 : Tree := centroidTree%
  "63038 63021 a 63035 63018 a s 63038 63021 a 63035 63018 a s r 63033 63015 a 63030 63013 a s 63033 63015 a 63030 63013 a s r s 33614630"
  "r"
private theorem mesh91to92LowPart147_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart147 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart148 : Tree := centroidTree%
  "63028 63010 a 63030 s 63028 63010 a 63030 s r 63027 s 33614462 r"
private theorem mesh91to92LowPart148_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart148 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart146 : Tree := .split .s mesh91to92LowPart147 mesh91to92LowPart148
private theorem mesh91to92LowPart146_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart146 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart147_ok,mesh91to92LowPart148_ok⟩

private def mesh91to92LowPart149 : Tree := centroidTree%
  "63003 62985 a 63000 62983 a s 63003 62985 a 63000 62983 a s r 63003 s 33614630 r 62997 s"
private theorem mesh91to92LowPart149_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart149 ⟨⟨791/2048,399/1024⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart145 : Tree := .split .a mesh91to92LowPart146 mesh91to92LowPart149
private theorem mesh91to92LowPart145_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart145 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart146_ok,mesh91to92LowPart149_ok⟩

private def mesh91to92LowPart150 : Tree := centroidTree%
  "62973 62937 a 62967 62932 a s 33614630 r 62962 62926 a 62956 62921 a s 33614462 r s"
private theorem mesh91to92LowPart150_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart150 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart144 : Tree := .split .a mesh91to92LowPart145 mesh91to92LowPart150
private theorem mesh91to92LowPart144_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart144 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart145_ok,mesh91to92LowPart150_ok⟩

private def mesh91to92LowPart151 : Tree := centroidTree%
  "62902 62867 a 62896 62861 a s 33614630 r 62891 62855 a 62895 s 33614462 r s 62841 a"
private theorem mesh91to92LowPart151_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart151 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart143 : Tree := .split .a mesh91to92LowPart144 mesh91to92LowPart151
private theorem mesh91to92LowPart143_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart143 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart144_ok,mesh91to92LowPart151_ok⟩

private def mesh91to92LowPart152 : Tree := centroidTree%
  "63022 62986 a 63016 62981 a s 33614295 r 63011 62976 a 63006 62970 a s 33614127 r s 62951 62915 a 62946 62910 a s 33614295 r 62950 33614127 r s"
  "a 62890 62818 a 62879 62807 a s a"
private theorem mesh91to92LowPart152_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart152 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart142 : Tree := .split .s mesh91to92LowPart143 mesh91to92LowPart152
private theorem mesh91to92LowPart142_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart142 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart143_ok,mesh91to92LowPart152_ok⟩

private def mesh91to92LowPart153 : Tree := centroidTree%
  "62770 62698 a 62758 62686 a s 62746 62674 a 62734 62661 a s s 62625 62552 a 62634 s 62622 s a"
private theorem mesh91to92LowPart153_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart153 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart141 : Tree := .split .a mesh91to92LowPart142 mesh91to92LowPart153
private theorem mesh91to92LowPart141_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart141 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart142_ok,mesh91to92LowPart153_ok⟩

private def mesh91to92LowPart101 : Tree := .split .s mesh91to92LowPart102 mesh91to92LowPart141
private theorem mesh91to92LowPart101_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart101 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart102_ok,mesh91to92LowPart141_ok⟩

private def mesh91to92LowPart69 : Tree := .split .a mesh91to92LowPart70 mesh91to92LowPart101
private theorem mesh91to92LowPart69_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart69 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart70_ok,mesh91to92LowPart101_ok⟩

private def mesh91to92LowPart13 : Tree := .split .s mesh91to92LowPart14 mesh91to92LowPart69
private theorem mesh91to92LowPart13_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart14_ok,mesh91to92LowPart69_ok⟩

private def mesh91to92LowPart11 : Tree := .split .a mesh91to92LowPart12 mesh91to92LowPart13
private theorem mesh91to92LowPart11_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart12_ok,mesh91to92LowPart13_ok⟩

private def mesh91to92LowPart156 : Tree := centroidTree%
  "J J J 6610286806 a 6593509704 6643841223 a s a J 6576732589 a 3 6610287020 a s 6660618554 6660618424 6694172848 s 6677395609 6727727190 a 6710950033 6744504398 6744504386 6761281568 a s 33612764 r"
  "a s s a a s a"
private theorem mesh91to92LowPart156_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart156 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart158 : Tree := centroidTree%
  "391716 J 6594230762 s 522491 784659 a 522507 784677 a s s a"
private theorem mesh91to92LowPart158_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart158 ⟨⟨7/32,35/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart161 : Tree := centroidTree%
  "6628178298 6643841439 6677395857 6660618621 6710950203 a s s a"
private theorem mesh91to92LowPart161_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart161 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart164 : Tree := centroidTree%
  "6694172957 6677395719 6727727301 a s"
private theorem mesh91to92LowPart164_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart164 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart167 : Tree := centroidTree%
  "6744504458"
private theorem mesh91to92LowPart167_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart167 ⟨⟨161/512,329/1024⟩,⟨0,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart170 : Tree := centroidTree%
  "6761281598 6778058810 6778058808 s 6778058810 r s"
private theorem mesh91to92LowPart170_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart170 ⟨⟨329/1024,665/2048⟩,⟨0,1/2⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart171 : Tree := centroidTree%
  "6778058780 6778058773 6794835972 a s F 6778058771 6794835986 s r F 6794835970 6794835967 63483 a s r a 6794835983 F 6794835975 63498 6794835974 63497 s r s r a F 63490 63481"
  "a 63489 63480 a s r a s s 6811613212 r"
private theorem mesh91to92LowPart171_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart171 ⟨⟨665/2048,21/64⟩,⟨0,1/2⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart169 : Tree := .split .a mesh91to92LowPart170 mesh91to92LowPart171
private theorem mesh91to92LowPart169_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart169 ⟨⟨329/1024,21/64⟩,⟨0,1/2⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart170_ok,mesh91to92LowPart171_ok⟩

private def mesh91to92LowPart172 : Tree := centroidTree%
  "33612592"
private theorem mesh91to92LowPart172_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart172 ⟨⟨329/1024,21/64⟩,⟨1/2,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart168 : Tree := .split .r mesh91to92LowPart169 mesh91to92LowPart172
private theorem mesh91to92LowPart168_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart168 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart169_ok,mesh91to92LowPart172_ok⟩

private def mesh91to92LowPart166 : Tree := .split .a mesh91to92LowPart167 mesh91to92LowPart168
private theorem mesh91to92LowPart166_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart166 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart167_ok,mesh91to92LowPart168_ok⟩

private def mesh91to92LowPart176 : Tree := centroidTree%
  "6744504442 6761281624 a 6761281654 6778058832 6778058815 F 6794836029 6794836028 s r s a a s"
private theorem mesh91to92LowPart176_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart176 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart179 : Tree := centroidTree%
  "6778058802 6794836016 s 6794835998 6794835990 F 6794835988 63511 63510 63505 a 63510 s r s r s a a"
private theorem mesh91to92LowPart179_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart179 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart180 : Tree := centroidTree%
  "F 6794835981 63504 s r 63503 s 63497 a F 63488 63479 a 63487 63478 a s r F 63486 63477 a 63485 63476 a s r s a"
private theorem mesh91to92LowPart180_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart180 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart178 : Tree := .split .a mesh91to92LowPart179 mesh91to92LowPart180
private theorem mesh91to92LowPart178_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart178 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart179_ok,mesh91to92LowPart180_ok⟩

private def mesh91to92LowPart183 : Tree := centroidTree%
  "F 6778058796 6794836003 a 6794836011 6794836002 a s r F 63518 6794835994 63517 63513 a s r 63517 s r 63510 a a"
private theorem mesh91to92LowPart183_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart183 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨499/512,999/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart184 : Tree := centroidTree%
  "6794836010 F 63525 63524 63520 a 63524 s r 63524 s r a F 63516 63508 a 63515 63507 a s r a"
private theorem mesh91to92LowPart184_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart184 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨999/1024,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart182 : Tree := .split .s mesh91to92LowPart183 mesh91to92LowPart184
private theorem mesh91to92LowPart182_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart182 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart183_ok,mesh91to92LowPart184_ok⟩

private def mesh91to92LowPart185 : Tree := centroidTree%
  "F 63501 63493 a 63500 63492 a s r F 63499 63491 a 63498 63489 a s r s F 63484 63475 a 63483 63474 a s r F 63482 63473 a"
  "63483 s r s a"
private theorem mesh91to92LowPart185_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart185 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart181 : Tree := .split .a mesh91to92LowPart182 mesh91to92LowPart185
private theorem mesh91to92LowPart181_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart181 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart182_ok,mesh91to92LowPart185_ok⟩

private def mesh91to92LowPart177 : Tree := .split .s mesh91to92LowPart178 mesh91to92LowPart181
private theorem mesh91to92LowPart177_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart177 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart178_ok,mesh91to92LowPart181_ok⟩

private def mesh91to92LowPart175 : Tree := .split .a mesh91to92LowPart176 mesh91to92LowPart177
private theorem mesh91to92LowPart175_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart175 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart176_ok,mesh91to92LowPart177_ok⟩

private def mesh91to92LowPart186 : Tree := centroidTree%
  "6878722194"
private theorem mesh91to92LowPart186_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart186 ⟨⟨161/512,21/64⟩,⟨1/4,1/2⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart174 : Tree := .split .r mesh91to92LowPart175 mesh91to92LowPart186
private theorem mesh91to92LowPart174_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart174 ⟨⟨161/512,21/64⟩,⟨0,1/2⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart175_ok,mesh91to92LowPart186_ok⟩

private def mesh91to92LowPart187 : Tree := centroidTree%
  "33612419"
private theorem mesh91to92LowPart187_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart187 ⟨⟨161/512,21/64⟩,⟨1/2,1⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart173 : Tree := .split .r mesh91to92LowPart174 mesh91to92LowPart187
private theorem mesh91to92LowPart173_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart173 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart174_ok,mesh91to92LowPart187_ok⟩

private def mesh91to92LowPart165 : Tree := .split .s mesh91to92LowPart166 mesh91to92LowPart173
private theorem mesh91to92LowPart165_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart165 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart166_ok,mesh91to92LowPart173_ok⟩

private def mesh91to92LowPart163 : Tree := .split .a mesh91to92LowPart164 mesh91to92LowPart165
private theorem mesh91to92LowPart163_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart163 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart164_ok,mesh91to92LowPart165_ok⟩

private def mesh91to92LowPart192 : Tree := centroidTree%
  "6710950144 6727727353 6727727342 6761281740 a s s"
private theorem mesh91to92LowPart192_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart192 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart194 : Tree := centroidTree%
  "6744504510 6744504498 6778058896 a s"
private theorem mesh91to92LowPart194_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart194 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart196 : Tree := centroidTree%
  "6761281710 6778058888 6778058871 a F 6778058886 6778058883 6794836091 a s r F 6794836083 6794836075 a 6794836082 6794836074 a s r a s a"
private theorem mesh91to92LowPart196_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart196 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart198 : Tree := centroidTree%
  "6778058919 6778058902 F 6778058900 6778058897 6794836104 a s r s a"
private theorem mesh91to92LowPart198_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart198 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart201 : Tree := centroidTree%
  "F 6778058883 6794836090 a r F 6794836098 6794836089 a r s"
private theorem mesh91to92LowPart201_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart201 ⟨⟨637/2048,1281/4096⟩,⟨0,1/4⟩,⟨503/512,1007/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart202 : Tree := centroidTree%
  "F 6794836081 6794836073 a 6794836080 F 6794836076 63599 s r a 63595 63591 a a s 6794836079 63599 a 6794836079 63599 a s 63595 63591 a 63594 63590 a s a s"
  "6811613300 r r"
private theorem mesh91to92LowPart202_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart202 ⟨⟨1281/4096,161/512⟩,⟨0,1/4⟩,⟨503/512,1007/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart200 : Tree := .split .a mesh91to92LowPart201 mesh91to92LowPart202
private theorem mesh91to92LowPart200_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart200 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨503/512,1007/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart201_ok,mesh91to92LowPart202_ok⟩

private def mesh91to92LowPart204 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart204_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart204 ⟨⟨637/2048,161/512⟩,⟨0,1/8⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart207 : Tree := centroidTree%
  "6794836097 6794836096 s 6794836087 F 6794836083 63606 63604 a s r 63606 s F 63605 63603 a 63605 63603 a s r 63605 s s a a"
private theorem mesh91to92LowPart207_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart207 ⟨⟨637/2048,1281/4096⟩,⟨1/8,3/16⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart208 : Tree := centroidTree%
  "F 6794836079 63602 s r 63602 s 63602 s 63598 a 63594 63590 a 63593 63589 a s 63593 63589 a 63593 63588 a s s a"
private theorem mesh91to92LowPart208_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart208 ⟨⟨1281/4096,161/512⟩,⟨1/8,3/16⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart206 : Tree := .split .a mesh91to92LowPart207 mesh91to92LowPart208
private theorem mesh91to92LowPart206_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart206 ⟨⟨637/2048,161/512⟩,⟨1/8,3/16⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart207_ok,mesh91to92LowPart208_ok⟩

private def mesh91to92LowPart209 : Tree := centroidTree%
  "6828390535"
private theorem mesh91to92LowPart209_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart209 ⟨⟨637/2048,161/512⟩,⟨3/16,1/4⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart205 : Tree := .split .r mesh91to92LowPart206 mesh91to92LowPart209
private theorem mesh91to92LowPart205_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart205 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart206_ok,mesh91to92LowPart209_ok⟩

private def mesh91to92LowPart203 : Tree := .split .r mesh91to92LowPart204 mesh91to92LowPart205
private theorem mesh91to92LowPart203_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart203 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart204_ok,mesh91to92LowPart205_ok⟩

private def mesh91to92LowPart199 : Tree := .split .s mesh91to92LowPart200 mesh91to92LowPart203
private theorem mesh91to92LowPart199_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart199 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart200_ok,mesh91to92LowPart203_ok⟩

private def mesh91to92LowPart197 : Tree := .split .a mesh91to92LowPart198 mesh91to92LowPart199
private theorem mesh91to92LowPart197_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart197 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart198_ok,mesh91to92LowPart199_ok⟩

private def mesh91to92LowPart195 : Tree := .split .s mesh91to92LowPart196 mesh91to92LowPart197
private theorem mesh91to92LowPart195_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart195 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart196_ok,mesh91to92LowPart197_ok⟩

private def mesh91to92LowPart193 : Tree := .split .s mesh91to92LowPart194 mesh91to92LowPart195
private theorem mesh91to92LowPart193_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart193 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart194_ok,mesh91to92LowPart195_ok⟩

private def mesh91to92LowPart191 : Tree := .split .a mesh91to92LowPart192 mesh91to92LowPart193
private theorem mesh91to92LowPart191_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart191 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart192_ok,mesh91to92LowPart193_ok⟩

private def mesh91to92LowPart210 : Tree := centroidTree%
  "6828390671"
private theorem mesh91to92LowPart210_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart210 ⟨⟨77/256,161/512⟩,⟨1/4,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart190 : Tree := .split .r mesh91to92LowPart191 mesh91to92LowPart210
private theorem mesh91to92LowPart190_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart190 ⟨⟨77/256,161/512⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart191_ok,mesh91to92LowPart210_ok⟩

private def mesh91to92LowPart211 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart211_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart211 ⟨⟨77/256,161/512⟩,⟨1/2,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart189 : Tree := .split .r mesh91to92LowPart190 mesh91to92LowPart211
private theorem mesh91to92LowPart189_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart189 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart190_ok,mesh91to92LowPart211_ok⟩

private def mesh91to92LowPart218 : Tree := centroidTree%
  "6761281646 6778058845 F 6778058843 6794836058 s r s a"
private theorem mesh91to92LowPart218_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart218 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart220 : Tree := centroidTree%
  "F 6794836044 6778058825 6794836032 a s r F 6794836025 6794836024 63546 63542 a s 6794836024 63546 63542 a s r s r F 6794836016 6794836015 63538 63533 a s 6794836015 63538 63533"
  "a s r s r a a"
private theorem mesh91to92LowPart220_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart220 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨125/128,1001/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart222 : Tree := centroidTree%
  "6794836040 F 6794836031 63553 63549 a 63553 63549 a s 63553 63549 a 63553 63549 a s r s r a"
private theorem mesh91to92LowPart222_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart222 ⟨⟨651/2048,1309/4096⟩,⟨0,1/4⟩,⟨1001/1024,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart224 : Tree := centroidTree%
  "F 63546 63541 a 63545 63541 a s 63546 63541 a 63545 63541 a s r 63545 63540 a 63545 s 63545 63540 a 63544 63540 a s r s r"
private theorem mesh91to92LowPart224_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart224 ⟨⟨1309/4096,2625/8192⟩,⟨0,1/4⟩,⟨1001/1024,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart225 : Tree := centroidTree%
  "F 63538 63537 63533 a 63537 63532 a s r 63537 s r"
private theorem mesh91to92LowPart225_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart225 ⟨⟨2625/8192,329/1024⟩,⟨0,1/4⟩,⟨1001/1024,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart223 : Tree := .split .a mesh91to92LowPart224 mesh91to92LowPart225
private theorem mesh91to92LowPart223_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart223 ⟨⟨1309/4096,329/1024⟩,⟨0,1/4⟩,⟨1001/1024,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart224_ok,mesh91to92LowPart225_ok⟩

private def mesh91to92LowPart221 : Tree := .split .a mesh91to92LowPart222 mesh91to92LowPart223
private theorem mesh91to92LowPart221_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart221 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨1001/1024,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart222_ok,mesh91to92LowPart223_ok⟩

private def mesh91to92LowPart219 : Tree := .split .s mesh91to92LowPart220 mesh91to92LowPart221
private theorem mesh91to92LowPart219_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart219 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart220_ok,mesh91to92LowPart221_ok⟩

private def mesh91to92LowPart217 : Tree := .split .a mesh91to92LowPart218 mesh91to92LowPart219
private theorem mesh91to92LowPart217_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart217 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart218_ok,mesh91to92LowPart219_ok⟩

private def mesh91to92LowPart227 : Tree := centroidTree%
  "6778058858 F 6778058856 6778058853 6794836061 a s r s F 6778058839 6794836046 a 6794836054 6794836046 a s r F 6794836053 63568 63568 6811613260 r 63567 s r 63567 s 63563 a a"
  "r s a"
private theorem mesh91to92LowPart227_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart227 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart231 : Tree := centroidTree%
  "F 6794836038 63560 63556 a s 6794836038 63560 63556 a s r 63560 63556 a 63559 63555 a s 63560 63556 a 63559 63555 a s r s r"
private theorem mesh91to92LowPart231_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart231 ⟨⟨651/2048,2611/8192⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart232 : Tree := centroidTree%
  "F 63552 63548 a 63552 63548 a s 63552 63548 a 63552 63548 a s r 63551 63547 a 63551 63547 a s 63551 63547 a 63551 63547 a s r s"
  "r"
private theorem mesh91to92LowPart232_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart232 ⟨⟨2611/8192,1309/4096⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart230 : Tree := .split .a mesh91to92LowPart231 mesh91to92LowPart232
private theorem mesh91to92LowPart230_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart230 ⟨⟨651/2048,1309/4096⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart231_ok,mesh91to92LowPart232_ok⟩

private def mesh91to92LowPart233 : Tree := centroidTree%
  "F 63545 63544 63539 a 63544 s r 63544 s r 63536 a"
private theorem mesh91to92LowPart233_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart233 ⟨⟨1309/4096,329/1024⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart229 : Tree := .split .a mesh91to92LowPart230 mesh91to92LowPart233
private theorem mesh91to92LowPart229_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart229 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart230_ok,mesh91to92LowPart233_ok⟩

private def mesh91to92LowPart235 : Tree := centroidTree%
  "F 63559 63555 a 63558 63554 a s 63559 63555 a 6811613251 s r 63558 63554 a 63558 s 6828390467 r s r F 63551 63550 63546 a 6828390459 s r 63550"
  "s r a"
private theorem mesh91to92LowPart235_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart235 ⟨⟨651/2048,1309/4096⟩,⟨0,1/4⟩,⟨1003/1024,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart236 : Tree := centroidTree%
  "F 63543 63534 a 63542 63533 a s r"
private theorem mesh91to92LowPart236_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart236 ⟨⟨1309/4096,329/1024⟩,⟨0,1/4⟩,⟨1003/1024,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart234 : Tree := .split .a mesh91to92LowPart235 mesh91to92LowPart236
private theorem mesh91to92LowPart234_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart234 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨1003/1024,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart235_ok,mesh91to92LowPart236_ok⟩

private def mesh91to92LowPart228 : Tree := .split .s mesh91to92LowPart229 mesh91to92LowPart234
private theorem mesh91to92LowPart228_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart228 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart229_ok,mesh91to92LowPart234_ok⟩

private def mesh91to92LowPart226 : Tree := .split .a mesh91to92LowPart227 mesh91to92LowPart228
private theorem mesh91to92LowPart226_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart226 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart227_ok,mesh91to92LowPart228_ok⟩

private def mesh91to92LowPart216 : Tree := .split .s mesh91to92LowPart217 mesh91to92LowPart226
private theorem mesh91to92LowPart216_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart216 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart217_ok,mesh91to92LowPart226_ok⟩

private def mesh91to92LowPart240 : Tree := centroidTree%
  "F 63531 63526 a 63531 s 63531 63526 a 63530 63526 a s r 63531 63530 63525 a 63530 s r s r 63530 s 63523 a"
private theorem mesh91to92LowPart240_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart240 ⟨⟨329/1024,1323/4096⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart241 : Tree := centroidTree%
  "F 63514 63506 a 63513 63505 a s r F 63512 63504 a 63511 63503 a s r s"
private theorem mesh91to92LowPart241_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart241 ⟨⟨1323/4096,665/2048⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart239 : Tree := .split .a mesh91to92LowPart240 mesh91to92LowPart241
private theorem mesh91to92LowPart239_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart239 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart240_ok,mesh91to92LowPart241_ok⟩

private def mesh91to92LowPart242 : Tree := centroidTree%
  "F 63497 63488 a 63496 63487 a s r F 63495 63486 a 63496 s r s 63482 a"
private theorem mesh91to92LowPart242_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart242 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart238 : Tree := .split .a mesh91to92LowPart239 mesh91to92LowPart242
private theorem mesh91to92LowPart238_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart238 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart239_ok,mesh91to92LowPart242_ok⟩

private def mesh91to92LowPart244 : Tree := centroidTree%
  "F 63528 63519 a 63527 63518 a s r F 63526 63517 a 63525 63516 a s r s F 63510 63502 a 63509 63501 a s r F 63508 63500 a"
  "63509 s r s a"
private theorem mesh91to92LowPart244_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart244 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart245 : Tree := centroidTree%
  "63495 63478 a 63493 63476 a s"
private theorem mesh91to92LowPart245_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart245 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart243 : Tree := .split .a mesh91to92LowPart244 mesh91to92LowPart245
private theorem mesh91to92LowPart243_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart243 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart244_ok,mesh91to92LowPart245_ok⟩

private def mesh91to92LowPart237 : Tree := .split .s mesh91to92LowPart238 mesh91to92LowPart243
private theorem mesh91to92LowPart237_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart237 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart238_ok,mesh91to92LowPart243_ok⟩

private def mesh91to92LowPart215 : Tree := .split .a mesh91to92LowPart216 mesh91to92LowPart237
private theorem mesh91to92LowPart215_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart215 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart216_ok,mesh91to92LowPart237_ok⟩

private def mesh91to92LowPart251 : Tree := centroidTree%
  "F 6794836068 6794836060 a 6794836067 6794836059 63581 63577 a s 6811613275 r a s r"
private theorem mesh91to92LowPart251_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart251 ⟨⟨161/512,1295/4096⟩,⟨0,1/4⟩,⟨251/256,1005/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart252 : Tree := centroidTree%
  "F 63574 63570 a 63574 63569 a s 6811613267 r 63573 63569 a 63573 63568 a s 6811613266 r s r F 63566 63561 a 63565 63561 a s 6811613259 r 63565"
  "63560 a 63565 s 6828390474 r s r a"
private theorem mesh91to92LowPart252_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart252 ⟨⟨1295/4096,651/2048⟩,⟨0,1/4⟩,⟨251/256,1005/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart250 : Tree := .split .a mesh91to92LowPart251 mesh91to92LowPart252
private theorem mesh91to92LowPart250_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart250 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨251/256,1005/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart251_ok,mesh91to92LowPart252_ok⟩

private def mesh91to92LowPart254 : Tree := centroidTree%
  "F 6794836066 63588 63584 a 63588 63584 a s s 6811613282 r 63581 63576 a 63580 63576 a s 6811613274 r 63580 63575 a 63579 63575 a s 6811613273 r s a"
  "r"
private theorem mesh91to92LowPart254_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart254 ⟨⟨161/512,1295/4096⟩,⟨0,1/4⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart255 : Tree := centroidTree%
  "F 63572 63568 a 63572 63567 a s 6828390481 r 63572 63571 63566 a s 6828390480 r s r F 63565 6828390473 r 63564 6845167688 r s r a"
private theorem mesh91to92LowPart255_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart255 ⟨⟨1295/4096,651/2048⟩,⟨0,1/4⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart253 : Tree := .split .a mesh91to92LowPart254 mesh91to92LowPart255
private theorem mesh91to92LowPart253_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart253 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart254_ok,mesh91to92LowPart255_ok⟩

private def mesh91to92LowPart249 : Tree := .split .s mesh91to92LowPart250 mesh91to92LowPart253
private theorem mesh91to92LowPart249_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart249 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart250_ok,mesh91to92LowPart253_ok⟩

private def mesh91to92LowPart256 : Tree := centroidTree%
  "F 63558 6828390466 r 63557 s r 63556 s 63549 a F 63541 63532 a 63540 63531 a s r F 63539 63530 a 63538 63529 a s r s a"
private theorem mesh91to92LowPart256_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart256 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart248 : Tree := .split .a mesh91to92LowPart249 mesh91to92LowPart256
private theorem mesh91to92LowPart248_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart248 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart249_ok,mesh91to92LowPart256_ok⟩

private def mesh91to92LowPart259 : Tree := centroidTree%
  "F 63587 63583 a 63587 63583 a s 63586 63582 a 63586 63582 a s s 63579 63574 a 63578 63574 a s 63578 63574 a 63578 s s a 63571 63563"
  "a 63570 63562 a s a 6861944934 r r"
private theorem mesh91to92LowPart259_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart259 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨503/512,1007/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart260 : Tree := centroidTree%
  "F 63585 63581 a 63585 63581 a s 6828390494 r 63585 6828390493 r s r F 63578 6845167702 r 63577 s r a F 63569 63561 a 63568 63560 a s r"
  "a"
private theorem mesh91to92LowPart260_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart260 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart258 : Tree := .split .s mesh91to92LowPart259 mesh91to92LowPart260
private theorem mesh91to92LowPart258_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart258 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart259_ok,mesh91to92LowPart260_ok⟩

private def mesh91to92LowPart261 : Tree := centroidTree%
  "F 63554 63545 a 63553 63544 a s r F 63552 63543 a 63551 63542 a s r s F 63537 63528 a 63536 63527 a s r F 63535 63526 a"
  "63536 s r s a"
private theorem mesh91to92LowPart261_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart261 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart257 : Tree := .split .a mesh91to92LowPart258 mesh91to92LowPart261
private theorem mesh91to92LowPart257_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart257 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart258_ok,mesh91to92LowPart261_ok⟩

private def mesh91to92LowPart247 : Tree := .split .s mesh91to92LowPart248 mesh91to92LowPart257
private theorem mesh91to92LowPart247_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart247 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart248_ok,mesh91to92LowPart257_ok⟩

private def mesh91to92LowPart262 : Tree := centroidTree%
  "F 63524 63515 a 63523 63514 a s r F 63522 63513 a 63521 63512 a s r s 63522 s 63508 a 63491 63474 a 63489 63472 a s 63487 63470"
  "a 63485 63468 a s s a"
private theorem mesh91to92LowPart262_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart262 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart246 : Tree := .split .a mesh91to92LowPart247 mesh91to92LowPart262
private theorem mesh91to92LowPart246_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart246 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart247_ok,mesh91to92LowPart262_ok⟩

private def mesh91to92LowPart214 : Tree := .split .s mesh91to92LowPart215 mesh91to92LowPart246
private theorem mesh91to92LowPart214_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart214 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart215_ok,mesh91to92LowPart246_ok⟩

private def mesh91to92LowPart263 : Tree := centroidTree%
  "7029717130"
private theorem mesh91to92LowPart263_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart263 ⟨⟨161/512,21/64⟩,⟨1/4,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart213 : Tree := .split .r mesh91to92LowPart214 mesh91to92LowPart263
private theorem mesh91to92LowPart213_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart213 ⟨⟨161/512,21/64⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart214_ok,mesh91to92LowPart263_ok⟩

private def mesh91to92LowPart264 : Tree := centroidTree%
  "33612245"
private theorem mesh91to92LowPart264_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart264 ⟨⟨161/512,21/64⟩,⟨1/2,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart212 : Tree := .split .r mesh91to92LowPart213 mesh91to92LowPart264
private theorem mesh91to92LowPart212_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart212 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart213_ok,mesh91to92LowPart264_ok⟩

private def mesh91to92LowPart188 : Tree := .split .a mesh91to92LowPart189 mesh91to92LowPart212
private theorem mesh91to92LowPart188_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart188 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart189_ok,mesh91to92LowPart212_ok⟩

private def mesh91to92LowPart162 : Tree := .split .s mesh91to92LowPart163 mesh91to92LowPart188
private theorem mesh91to92LowPart162_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart162 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart163_ok,mesh91to92LowPart188_ok⟩

private def mesh91to92LowPart160 : Tree := .split .a mesh91to92LowPart161 mesh91to92LowPart162
private theorem mesh91to92LowPart160_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart160 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart161_ok,mesh91to92LowPart162_ok⟩

private def mesh91to92LowPart268 : Tree := centroidTree%
  "6678509966 981215 1177884 a 981225 1177894 a s s"
private theorem mesh91to92LowPart268_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart268 ⟨⟨35/128,147/512⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart271 : Tree := centroidTree%
  "6694173046 6744504628 a 6727727471 6761281830 6761281797 6761281789 6778058988 a 6778059003 6778058987 a s s a a s"
private theorem mesh91to92LowPart271_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart271 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart274 : Tree := centroidTree%
  "6744504681 6745815370 6761281853 a s"
private theorem mesh91to92LowPart274_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart274 ⟨⟨147/512,301/1024⟩,⟨0,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart276 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart276_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart276 ⟨⟨301/1024,77/256⟩,⟨0,1/8⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart279 : Tree := centroidTree%
  "6761281823 6761281817 6778059017 a s"
private theorem mesh91to92LowPart279_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart279 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart280 : Tree := centroidTree%
  "6778059002 6778058999 6794836206 a s 6794836199 6794836190 a F 6794836198 r 6794836189 a s a 6778058998 6794836205 a 6794836213 F 6794836205 r a s F 6811613413 r F 6811613405 r a F"
  "6811613412 r F 6811613404 r a s a s"
private theorem mesh91to92LowPart280_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart280 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart278 : Tree := .split .a mesh91to92LowPart279 mesh91to92LowPart280
private theorem mesh91to92LowPart278_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart278 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart279_ok,mesh91to92LowPart280_ok⟩

private def mesh91to92LowPart282 : Tree := centroidTree%
  "6778059032 6778059013 6794836221 a 6778059012 6794836220 a s a 6778059030 6794836227 F 6794836219 r a F 6794836226 r F 6811613434 r a s a s"
private theorem mesh91to92LowPart282_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart282 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart284 : Tree := centroidTree%
  "F 6794836212 r F 6811613420 r a F 6794836211 r F 6811613419 r a s F 6811613411 r F 6811613403 r a F 6828390626 r F 6828390618 r a s a"
private theorem mesh91to92LowPart284_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart284 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart285 : Tree := centroidTree%
  "F 6811613426 r F 6811613418 r a F 6811613425 r F 6828390633 r a s F 6828390625 r F 6828390617 r a F 6845167841 r F 6845167832 r a s a"
private theorem mesh91to92LowPart285_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart285 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart283 : Tree := .split .s mesh91to92LowPart284 mesh91to92LowPart285
private theorem mesh91to92LowPart283_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart283 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart284_ok,mesh91to92LowPart285_ok⟩

private def mesh91to92LowPart281 : Tree := .split .a mesh91to92LowPart282 mesh91to92LowPart283
private theorem mesh91to92LowPart281_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart281 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart282_ok,mesh91to92LowPart283_ok⟩

private def mesh91to92LowPart277 : Tree := .split .s mesh91to92LowPart278 mesh91to92LowPart281
private theorem mesh91to92LowPart277_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart277 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart278_ok,mesh91to92LowPart281_ok⟩

private def mesh91to92LowPart275 : Tree := .split .r mesh91to92LowPart276 mesh91to92LowPart277
private theorem mesh91to92LowPart275_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart275 ⟨⟨301/1024,77/256⟩,⟨0,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart276_ok,mesh91to92LowPart277_ok⟩

private def mesh91to92LowPart273 : Tree := .split .a mesh91to92LowPart274 mesh91to92LowPart275
private theorem mesh91to92LowPart273_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart273 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart274_ok,mesh91to92LowPart275_ok⟩

private def mesh91to92LowPart287 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart287_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart287 ⟨⟨147/512,77/256⟩,⟨0,1/8⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart290 : Tree := centroidTree%
  "6762592591 6778059062 6778059045 a 6778059060 6778059043 F 6794836257 r 6794836248 a s a s a"
private theorem mesh91to92LowPart290_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart290 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart291 : Tree := centroidTree%
  "1308951 6779369777 a F s 1374485 F 6794836264 r a 1374486 F 6794836263 r a s F 6794836256 r F 6794836247 r a F 6811613471 r F 6811613462 r a s a"
  "F s a"
private theorem mesh91to92LowPart291_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart291 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart289 : Tree := .split .s mesh91to92LowPart290 mesh91to92LowPart291
private theorem mesh91to92LowPart289_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart289 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart290_ok,mesh91to92LowPart291_ok⟩

private def mesh91to92LowPart295 : Tree := centroidTree%
  "6778059026 6794836234 a 6794836241 F 6794836233 r a s F 6794836225 r F 6811613433 r a F 6811613441 r F 6811613432 r a s a"
private theorem mesh91to92LowPart295_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart295 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨255/256,1021/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart296 : Tree := centroidTree%
  "F 6794836241 r F 6811613448 r a F 6794836240 r F 6811613447 r a s F 6811613440 r F 6828390647 r a F 6828390655 r F 6828390646 r a s a"
private theorem mesh91to92LowPart296_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart296 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨1021/1024,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart294 : Tree := .split .s mesh91to92LowPart295 mesh91to92LowPart296
private theorem mesh91to92LowPart294_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart294 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart295_ok,mesh91to92LowPart296_ok⟩

private def mesh91to92LowPart298 : Tree := centroidTree%
  "F 6828390641 r F 6828390632 r a F 6828390640 r F 6845167847 r a s F 6845167840 r F 6845167831 r a F 6845167839 r F 6845167830 r a s a"
private theorem mesh91to92LowPart298_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart298 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1021/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart299 : Tree := centroidTree%
  "F 6845167855 r F 6845167846 r a F 6845167854 r F 6861945061 r a s F 6861945054 r F 6861945045 r a F 6861945053 r F 6861945044 r a s a"
private theorem mesh91to92LowPart299_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart299 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨1021/1024,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart297 : Tree := .split .s mesh91to92LowPart298 mesh91to92LowPart299
private theorem mesh91to92LowPart297_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart297 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart298_ok,mesh91to92LowPart299_ok⟩

private def mesh91to92LowPart293 : Tree := .split .a mesh91to92LowPart294 mesh91to92LowPart297
private theorem mesh91to92LowPart293_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart293 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart294_ok,mesh91to92LowPart297_ok⟩

private def mesh91to92LowPart300 : Tree := centroidTree%
  "F 6811613455 r F 6811613446 r a F s F 6828390654 r F 6845167862 r a F s a F s F 6845167853 r 6861945061 a F s 6878722268 6878722260 a F"
  "s a F s a"
private theorem mesh91to92LowPart300_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart300 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart292 : Tree := .split .s mesh91to92LowPart293 mesh91to92LowPart300
private theorem mesh91to92LowPart292_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart292 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart293_ok,mesh91to92LowPart300_ok⟩

private def mesh91to92LowPart288 : Tree := .split .a mesh91to92LowPart289 mesh91to92LowPart292
private theorem mesh91to92LowPart288_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart288 ⟨⟨147/512,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart289_ok,mesh91to92LowPart292_ok⟩

private def mesh91to92LowPart286 : Tree := .split .r mesh91to92LowPart287 mesh91to92LowPart288
private theorem mesh91to92LowPart286_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart286 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart287_ok,mesh91to92LowPart288_ok⟩

private def mesh91to92LowPart272 : Tree := .split .s mesh91to92LowPart273 mesh91to92LowPart286
private theorem mesh91to92LowPart272_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart272 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart273_ok,mesh91to92LowPart286_ok⟩

private def mesh91to92LowPart270 : Tree := .split .s mesh91to92LowPart271 mesh91to92LowPart272
private theorem mesh91to92LowPart270_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart270 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart271_ok,mesh91to92LowPart272_ok⟩

private def mesh91to92LowPart301 : Tree := centroidTree%
  "6895499652"
private theorem mesh91to92LowPart301_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart301 ⟨⟨147/512,77/256⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart269 : Tree := .split .r mesh91to92LowPart270 mesh91to92LowPart301
private theorem mesh91to92LowPart269_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart269 ⟨⟨147/512,77/256⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart270_ok,mesh91to92LowPart301_ok⟩

private def mesh91to92LowPart267 : Tree := .split .a mesh91to92LowPart268 mesh91to92LowPart269
private theorem mesh91to92LowPart267_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart267 ⟨⟨35/128,77/256⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart268_ok,mesh91to92LowPart269_ok⟩

private def mesh91to92LowPart302 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart302_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart302 ⟨⟨35/128,77/256⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart266 : Tree := .split .r mesh91to92LowPart267 mesh91to92LowPart302
private theorem mesh91to92LowPart266_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart266 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart267_ok,mesh91to92LowPart302_ok⟩

private def mesh91to92LowPart310 : Tree := centroidTree%
  "6744504554 6761281767 6761281761 6778058960 a s s"
private theorem mesh91to92LowPart310_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart310 ⟨⟨77/256,623/2048⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart311 : Tree := centroidTree%
  "6761281737 6761281731 6778058930 a s F 6778058945 6778058928 6794836141 6794836133 a s a 6778058941 6794836149 a 6778058940 6794836148 a s 6794836140 6794836139 6794836138 6794836134 a s s 6794836132 6794836131 s a a"
  "s 6794836165 r r s"
private theorem mesh91to92LowPart311_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart311 ⟨⟨623/2048,315/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart309 : Tree := .split .a mesh91to92LowPart310 mesh91to92LowPart311
private theorem mesh91to92LowPart309_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart309 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart310_ok,mesh91to92LowPart311_ok⟩

private def mesh91to92LowPart315 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart315_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart315 ⟨⟨315/1024,637/2048⟩,⟨0,1/8⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart318 : Tree := centroidTree%
  "6778058915 6794836112 6794836103 a 6794836111 6794836102 F 63624 63622 a 63624 63622 a s r F 63620 63618 a 63620 63618 a s r a s a s a"
private theorem mesh91to92LowPart318_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart318 ⟨⟨315/1024,637/2048⟩,⟨1/8,3/16⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart320 : Tree := centroidTree%
  "6778058911 6794836118 a 6794836126 6794836117 a s"
private theorem mesh91to92LowPart320_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart320 ⟨⟨315/1024,1267/4096⟩,⟨1/8,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart322 : Tree := centroidTree%
  "6794836110 F 63624 63622 a 63624 63621 a s r F 63623 63621 a 63623 63621 a s r s F 63620 63617 a 63619 63617 a s r F 63619 63617"
  "a 63619 s r s a a"
private theorem mesh91to92LowPart322_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart322 ⟨⟨1267/4096,637/2048⟩,⟨1/8,3/16⟩,⟨1009/1024,2019/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart324 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart324_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart324 ⟨⟨1267/4096,637/2048⟩,⟨1/8,5/32⟩,⟨2019/2048,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart326 : Tree := centroidTree%
  "6794836108 63631 63629 a s 6794836104 63627 63625 a s a 63631 63629 a 63631 63629 a s 63627 63625 a 63626 63624 a s a s"
private theorem mesh91to92LowPart326_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart326 ⟨⟨1267/4096,2541/8192⟩,⟨5/32,3/16⟩,⟨2019/2048,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart327 : Tree := centroidTree%
  "63623 63621 a 63623 63621 a s 63619 a 63622 63620 a 63622 63620 a s 63619 a s"
private theorem mesh91to92LowPart327_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart327 ⟨⟨2541/8192,637/2048⟩,⟨5/32,3/16⟩,⟨2019/2048,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart325 : Tree := .split .a mesh91to92LowPart326 mesh91to92LowPart327
private theorem mesh91to92LowPart325_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart325 ⟨⟨1267/4096,637/2048⟩,⟨5/32,3/16⟩,⟨2019/2048,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart326_ok,mesh91to92LowPart327_ok⟩

private def mesh91to92LowPart323 : Tree := .split .r mesh91to92LowPart324 mesh91to92LowPart325
private theorem mesh91to92LowPart323_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart323 ⟨⟨1267/4096,637/2048⟩,⟨1/8,3/16⟩,⟨2019/2048,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart324_ok,mesh91to92LowPart325_ok⟩

private def mesh91to92LowPart321 : Tree := .split .s mesh91to92LowPart322 mesh91to92LowPart323
private theorem mesh91to92LowPart321_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart321 ⟨⟨1267/4096,637/2048⟩,⟨1/8,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart322_ok,mesh91to92LowPart323_ok⟩

private def mesh91to92LowPart319 : Tree := .split .a mesh91to92LowPart320 mesh91to92LowPart321
private theorem mesh91to92LowPart319_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart319 ⟨⟨315/1024,637/2048⟩,⟨1/8,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart320_ok,mesh91to92LowPart321_ok⟩

private def mesh91to92LowPart317 : Tree := .split .s mesh91to92LowPart318 mesh91to92LowPart319
private theorem mesh91to92LowPart317_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart317 ⟨⟨315/1024,637/2048⟩,⟨1/8,3/16⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart318_ok,mesh91to92LowPart319_ok⟩

private def mesh91to92LowPart328 : Tree := centroidTree%
  "6811613351"
private theorem mesh91to92LowPart328_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart328 ⟨⟨315/1024,637/2048⟩,⟨3/16,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart316 : Tree := .split .r mesh91to92LowPart317 mesh91to92LowPart328
private theorem mesh91to92LowPart316_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart316 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart317_ok,mesh91to92LowPart328_ok⟩

private def mesh91to92LowPart314 : Tree := .split .r mesh91to92LowPart315 mesh91to92LowPart316
private theorem mesh91to92LowPart314_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart314 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart315_ok,mesh91to92LowPart316_ok⟩

private def mesh91to92LowPart330 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart330_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart330 ⟨⟨637/2048,161/512⟩,⟨0,1/8⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart334 : Tree := centroidTree%
  "6794836094 6794836093 63616 s s F 63613 63611 a 63613 63611 a s r F 63612 63610 a 63612 63610 a s r s 63612 s a 63609 63605 a 63609 63604"
  "a s 63608 63604 a 63608 63603 a s s a"
private theorem mesh91to92LowPart334_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart334 ⟨⟨637/2048,1281/4096⟩,⟨1/8,3/16⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart335 : Tree := centroidTree%
  "63601 63596 a 63600 63596 a s 63600 63595 a 63599 63595 a s s 63592 63588 a 63592 63587 a s 63592 s a"
private theorem mesh91to92LowPart335_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart335 ⟨⟨1281/4096,161/512⟩,⟨1/8,3/16⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart333 : Tree := .split .a mesh91to92LowPart334 mesh91to92LowPart335
private theorem mesh91to92LowPart333_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart333 ⟨⟨637/2048,161/512⟩,⟨1/8,3/16⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart334_ok,mesh91to92LowPart335_ok⟩

private def mesh91to92LowPart336 : Tree := centroidTree%
  "F F 6828390525 6828390516 a 6845167742 s 6845167724 63591 a 6845167725 s a r r"
private theorem mesh91to92LowPart336_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart336 ⟨⟨637/2048,161/512⟩,⟨1/8,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart332 : Tree := .split .s mesh91to92LowPart333 mesh91to92LowPart336
private theorem mesh91to92LowPart332_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart332 ⟨⟨637/2048,161/512⟩,⟨1/8,3/16⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart333_ok,mesh91to92LowPart336_ok⟩

private def mesh91to92LowPart337 : Tree := centroidTree%
  "6845167749"
private theorem mesh91to92LowPart337_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart337 ⟨⟨637/2048,161/512⟩,⟨3/16,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart331 : Tree := .split .r mesh91to92LowPart332 mesh91to92LowPart337
private theorem mesh91to92LowPart331_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart331 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart332_ok,mesh91to92LowPart337_ok⟩

private def mesh91to92LowPart329 : Tree := .split .r mesh91to92LowPart330 mesh91to92LowPart331
private theorem mesh91to92LowPart329_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart329 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart330_ok,mesh91to92LowPart331_ok⟩

private def mesh91to92LowPart313 : Tree := .split .a mesh91to92LowPart314 mesh91to92LowPart329
private theorem mesh91to92LowPart313_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart313 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart314_ok,mesh91to92LowPart329_ok⟩

private def mesh91to92LowPart339 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart339_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart339 ⟨⟨315/1024,161/512⟩,⟨0,1/8⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart342 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart342_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart342 ⟨⟨315/1024,161/512⟩,⟨1/8,5/32⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart347 : Tree := centroidTree%
  "6794836125"
private theorem mesh91to92LowPart347_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart347 ⟨⟨315/1024,2527/8192⟩,⟨5/32,3/16⟩,⟨505/512,1011/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart349 : Tree := centroidTree%
  "6794836122 F 6811613337 r 63643 a s 6794836118 63641 63639 a s a F 6811613337 r 63643 a F 6811613337 r 63643 a s 63641 63639 a 63641 63639 a s a"
  "s"
private theorem mesh91to92LowPart349_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart349 ⟨⟨315/1024,2527/8192⟩,⟨5/32,3/16⟩,⟨1011/1024,2023/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart350 : Tree := centroidTree%
  "F 6811613337 r 63643 a 63644 63642 a s 63640 63638 a 63640 63638 a s a 63644 63642 a 63644 63642 a s 63640 63638 a 63640 63638 a s a"
  "s"
private theorem mesh91to92LowPart350_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart350 ⟨⟨315/1024,2527/8192⟩,⟨5/32,3/16⟩,⟨2023/2048,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart348 : Tree := .split .s mesh91to92LowPart349 mesh91to92LowPart350
private theorem mesh91to92LowPart348_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart348 ⟨⟨315/1024,2527/8192⟩,⟨5/32,3/16⟩,⟨1011/1024,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart349_ok,mesh91to92LowPart350_ok⟩

private def mesh91to92LowPart346 : Tree := .split .s mesh91to92LowPart347 mesh91to92LowPart348
private theorem mesh91to92LowPart346_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart346 ⟨⟨315/1024,2527/8192⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart347_ok,mesh91to92LowPart348_ok⟩

private def mesh91to92LowPart353 : Tree := centroidTree%
  "6794836117 6794836115 63638 63636 a s 6794836111 63634 63632 a s a s"
private theorem mesh91to92LowPart353_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart353 ⟨⟨2527/8192,1267/4096⟩,⟨5/32,3/16⟩,⟨505/512,2021/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart354 : Tree := centroidTree%
  "63638 63636 a 63638 63636 a s 63634 63632 a 63634 63631 a s a 63638 63635 a 63637 63635 a s 63633 63631 a 63633 63631 a s a s"
private theorem mesh91to92LowPart354_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart354 ⟨⟨2527/8192,1267/4096⟩,⟨5/32,3/16⟩,⟨2021/2048,1011/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart352 : Tree := .split .s mesh91to92LowPart353 mesh91to92LowPart354
private theorem mesh91to92LowPart352_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart352 ⟨⟨2527/8192,1267/4096⟩,⟨5/32,3/16⟩,⟨505/512,1011/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart353_ok,mesh91to92LowPart354_ok⟩

private def mesh91to92LowPart355 : Tree := centroidTree%
  "63637 63635 a 63637 63635 a s 63633 63631 a 63633 63630 a s a 63637 63635 a 63636 63634 a s 63632 63630 a 63632 63630 a s a s 63636"
  "63634 a 63636 s 63632 a 63636 63632 a s s"
private theorem mesh91to92LowPart355_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart355 ⟨⟨2527/8192,1267/4096⟩,⟨5/32,3/16⟩,⟨1011/1024,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart351 : Tree := .split .s mesh91to92LowPart352 mesh91to92LowPart355
private theorem mesh91to92LowPart351_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart351 ⟨⟨2527/8192,1267/4096⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart352_ok,mesh91to92LowPart355_ok⟩

private def mesh91to92LowPart345 : Tree := .split .a mesh91to92LowPart346 mesh91to92LowPart351
private theorem mesh91to92LowPart345_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart345 ⟨⟨315/1024,1267/4096⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart346_ok,mesh91to92LowPart351_ok⟩

private def mesh91to92LowPart358 : Tree := centroidTree%
  "63630 63628 a 63630 63628 a s 63626 63624 a 63626 s a 63630 63628 a 63630 63628 a s 63626 a s 63622 63618 a 63622 63618 a s a"
private theorem mesh91to92LowPart358_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart358 ⟨⟨1267/4096,637/2048⟩,⟨5/32,3/16⟩,⟨505/512,2021/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart359 : Tree := centroidTree%
  "63630 63627 a 63629 63627 a s 63626 a 63629 63627 a 63629 s 63625 a s 63622 63617 a 63621 63617 a s a"
private theorem mesh91to92LowPart359_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart359 ⟨⟨1267/4096,637/2048⟩,⟨5/32,3/16⟩,⟨2021/2048,1011/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart357 : Tree := .split .s mesh91to92LowPart358 mesh91to92LowPart359
private theorem mesh91to92LowPart357_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart357 ⟨⟨1267/4096,637/2048⟩,⟨5/32,3/16⟩,⟨505/512,1011/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart358_ok,mesh91to92LowPart359_ok⟩

private def mesh91to92LowPart360 : Tree := centroidTree%
  "63629 63625 a 63629 63624 a s 63621 63616 a 63620 63616 a s a 63628 63624 a 63628 63623 a s 63620 63615 a 63619 63615 a s a s"
private theorem mesh91to92LowPart360_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart360 ⟨⟨1267/4096,637/2048⟩,⟨5/32,3/16⟩,⟨1011/1024,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart356 : Tree := .split .s mesh91to92LowPart357 mesh91to92LowPart360
private theorem mesh91to92LowPart356_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart356 ⟨⟨1267/4096,637/2048⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart357_ok,mesh91to92LowPart360_ok⟩

private def mesh91to92LowPart344 : Tree := .split .a mesh91to92LowPart345 mesh91to92LowPart356
private theorem mesh91to92LowPart344_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart344 ⟨⟨315/1024,637/2048⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart345_ok,mesh91to92LowPart356_ok⟩

private def mesh91to92LowPart362 : Tree := centroidTree%
  "63614 63610 a 63613 63609 a s 63605 63601 a 63605 63601 a s a 63613 63609 a 63612 63608 a s 63605 a s 63612 63608 a 63612 63607 a s"
  "63604 a 63612 63603 a s s"
private theorem mesh91to92LowPart362_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart362 ⟨⟨637/2048,1281/4096⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart363 : Tree := centroidTree%
  "63598 63589 a 63597 63588 a s 63596 63587 a 63595 F a s s"
private theorem mesh91to92LowPart363_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart363 ⟨⟨1281/4096,161/512⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart361 : Tree := .split .a mesh91to92LowPart362 mesh91to92LowPart363
private theorem mesh91to92LowPart361_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart361 ⟨⟨637/2048,161/512⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart362_ok,mesh91to92LowPart363_ok⟩

private def mesh91to92LowPart343 : Tree := .split .a mesh91to92LowPart344 mesh91to92LowPart361
private theorem mesh91to92LowPart343_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart343 ⟨⟨315/1024,161/512⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart344_ok,mesh91to92LowPart361_ok⟩

private def mesh91to92LowPart341 : Tree := .split .r mesh91to92LowPart342 mesh91to92LowPart343
private theorem mesh91to92LowPart341_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart341 ⟨⟨315/1024,161/512⟩,⟨1/8,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart342_ok,mesh91to92LowPart343_ok⟩

private def mesh91to92LowPart364 : Tree := centroidTree%
  "6878722219"
private theorem mesh91to92LowPart364_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart364 ⟨⟨315/1024,161/512⟩,⟨3/16,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart340 : Tree := .split .r mesh91to92LowPart341 mesh91to92LowPart364
private theorem mesh91to92LowPart340_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart340 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart341_ok,mesh91to92LowPart364_ok⟩

private def mesh91to92LowPart338 : Tree := .split .r mesh91to92LowPart339 mesh91to92LowPart340
private theorem mesh91to92LowPart338_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart338 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart339_ok,mesh91to92LowPart340_ok⟩

private def mesh91to92LowPart312 : Tree := .split .s mesh91to92LowPart313 mesh91to92LowPart338
private theorem mesh91to92LowPart312_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart312 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart313_ok,mesh91to92LowPart338_ok⟩

private def mesh91to92LowPart308 : Tree := .split .a mesh91to92LowPart309 mesh91to92LowPart312
private theorem mesh91to92LowPart308_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart308 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart309_ok,mesh91to92LowPart312_ok⟩

private def mesh91to92LowPart367 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart367_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart367 ⟨⟨77/256,315/1024⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart371 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart371_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart371 ⟨⟨77/256,315/1024⟩,⟨1/8,5/32⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart373 : Tree := centroidTree%
  "318830815 6778058958 a 6778058973 6778058954 6794836162 a 6794836170 F a s a s"
private theorem mesh91to92LowPart373_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart373 ⟨⟨77/256,623/2048⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart375 : Tree := centroidTree%
  "6794836155 6794836147 a 6794836154 6794836146 6794836144 F 6811613356 r F 6811613354 r a F 6811613355 r F 6811613353 r a s a s a s 6794836153 F s 6794836144 F a F"
  "s a F s s"
private theorem mesh91to92LowPart375_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart375 ⟨⟨623/2048,1253/4096⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart379 : Tree := centroidTree%
  "6794836137 6794836133 F 6811613346 r a 6794836132 F 6811613346 r a s a 6794836137 6794836132 F 6811613346 r a 6794836132 F 6811613346 r a s a s"
private theorem mesh91to92LowPart379_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart379 ⟨⟨1253/4096,2513/8192⟩,⟨5/32,3/16⟩,⟨253/256,2025/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart381 : Tree := centroidTree%
  "F 6811613344 r F 6811613342 r a F 6811613344 r F 6811613342 r a s 63648 63646 a 63648 63646 a s a"
private theorem mesh91to92LowPart381_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart381 ⟨⟨2513/8192,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,4049/4096⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart382 : Tree := centroidTree%
  "F 6811613344 r F 6811613342 r a F 6811613344 r 63649 a s 63648 63645 a 63647 63645 a s a"
private theorem mesh91to92LowPart382_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart382 ⟨⟨2513/8192,315/1024⟩,⟨5/32,3/16⟩,⟨4049/4096,2025/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart380 : Tree := .split .s mesh91to92LowPart381 mesh91to92LowPart382
private theorem mesh91to92LowPart380_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart380 ⟨⟨2513/8192,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,2025/2048⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart381_ok,mesh91to92LowPart382_ok⟩

private def mesh91to92LowPart378 : Tree := .split .a mesh91to92LowPart379 mesh91to92LowPart380
private theorem mesh91to92LowPart378_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart378 ⟨⟨1253/4096,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,2025/2048⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart379_ok,mesh91to92LowPart380_ok⟩

private def mesh91to92LowPart384 : Tree := centroidTree%
  "6794836136 6794836132 F 6811613346 r a 6794836131 63653 a s a F 6811613351 r F 6811613349 r a F 6811613351 r F a s F 6811613347 r 63653 a F s a"
  "s"
private theorem mesh91to92LowPart384_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart384 ⟨⟨1253/4096,2513/8192⟩,⟨5/32,3/16⟩,⟨2025/2048,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart385 : Tree := centroidTree%
  "63651 63649 a 63651 63649 a s 63647 63645 a 63647 F a s a F s"
private theorem mesh91to92LowPart385_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart385 ⟨⟨2513/8192,315/1024⟩,⟨5/32,3/16⟩,⟨2025/2048,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart383 : Tree := .split .a mesh91to92LowPart384 mesh91to92LowPart385
private theorem mesh91to92LowPart383_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart383 ⟨⟨1253/4096,315/1024⟩,⟨5/32,3/16⟩,⟨2025/2048,1013/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart384_ok,mesh91to92LowPart385_ok⟩

private def mesh91to92LowPart377 : Tree := .split .s mesh91to92LowPart378 mesh91to92LowPart383
private theorem mesh91to92LowPart377_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart377 ⟨⟨1253/4096,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart378_ok,mesh91to92LowPart383_ok⟩

private def mesh91to92LowPart386 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart386_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart386 ⟨⟨1253/4096,315/1024⟩,⟨5/32,3/16⟩,⟨1013/1024,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart376 : Tree := .split .s mesh91to92LowPart377 mesh91to92LowPart386
private theorem mesh91to92LowPart376_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart376 ⟨⟨1253/4096,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart377_ok,mesh91to92LowPart386_ok⟩

private def mesh91to92LowPart374 : Tree := .split .a mesh91to92LowPart375 mesh91to92LowPart376
private theorem mesh91to92LowPart374_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart374 ⟨⟨623/2048,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart375_ok,mesh91to92LowPart376_ok⟩

private def mesh91to92LowPart372 : Tree := .split .a mesh91to92LowPart373 mesh91to92LowPart374
private theorem mesh91to92LowPart372_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart372 ⟨⟨77/256,315/1024⟩,⟨5/32,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart373_ok,mesh91to92LowPart374_ok⟩

private def mesh91to92LowPart370 : Tree := .split .r mesh91to92LowPart371 mesh91to92LowPart372
private theorem mesh91to92LowPart370_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart370 ⟨⟨77/256,315/1024⟩,⟨1/8,3/16⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart371_ok,mesh91to92LowPart372_ok⟩

private def mesh91to92LowPart387 : Tree := centroidTree%
  "6828390635"
private theorem mesh91to92LowPart387_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart387 ⟨⟨77/256,315/1024⟩,⟨3/16,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart369 : Tree := .split .r mesh91to92LowPart370 mesh91to92LowPart387
private theorem mesh91to92LowPart369_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart369 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart370_ok,mesh91to92LowPart387_ok⟩

private def mesh91to92LowPart390 : Tree := centroidTree%
  "6778058971 6778058969 6794836176 a s 6794836169 F 6811613376 r a F 6794836168 r F 6811613375 r a s a"
private theorem mesh91to92LowPart390_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart390 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨507/512,1015/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart391 : Tree := centroidTree%
  "6794836184 6794836175 a 6794836183 F 6811613390 r a s F 6811613383 r F 6811613374 r a F 6811613382 r F 6828390589 r a s a"
private theorem mesh91to92LowPart391_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart391 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨1015/1024,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart389 : Tree := .split .s mesh91to92LowPart390 mesh91to92LowPart391
private theorem mesh91to92LowPart389_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart389 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart390_ok,mesh91to92LowPart391_ok⟩

private def mesh91to92LowPart393 : Tree := centroidTree%
  "F 6811613368 r F 6828390575 r a F 6828390583 r F 6828390574 r a s F 6845167783 r F 6845167774 r a F 6845167782 r F 6845167773 r a s a"
private theorem mesh91to92LowPart393_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart393 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨507/512,1015/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart394 : Tree := centroidTree%
  "F 6828390582 r F 6845167789 r a F 6828390581 r F 6845167788 r a s F 6845167781 r F 6845167772 r a F 6861944996 r F 6861944987 r a s a"
private theorem mesh91to92LowPart394_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart394 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨1015/1024,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart392 : Tree := .split .s mesh91to92LowPart393 mesh91to92LowPart394
private theorem mesh91to92LowPart392_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart392 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart393_ok,mesh91to92LowPart394_ok⟩

private def mesh91to92LowPart388 : Tree := .split .a mesh91to92LowPart389 mesh91to92LowPart392
private theorem mesh91to92LowPart388_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart388 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart389_ok,mesh91to92LowPart392_ok⟩

private def mesh91to92LowPart368 : Tree := .split .s mesh91to92LowPart369 mesh91to92LowPart388
private theorem mesh91to92LowPart368_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart368 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart369_ok,mesh91to92LowPart388_ok⟩

private def mesh91to92LowPart366 : Tree := .split .r mesh91to92LowPart367 mesh91to92LowPart368
private theorem mesh91to92LowPart366_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart366 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart367_ok,mesh91to92LowPart368_ok⟩

private def mesh91to92LowPart396 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart396_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart396 ⟨⟨315/1024,161/512⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart402 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart402_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart402 ⟨⟨315/1024,637/2048⟩,⟨1/8,5/32⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart405 : Tree := centroidTree%
  "63644 63642 a 63644 63641 a s 63640 63637 a 63639 63637 a s a 63643 63641 a 63643 63641 a s 63639 63637 a 63639 s a s 63636 63631 a"
  "63635 63631 a s a"
private theorem mesh91to92LowPart405_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart405 ⟨⟨315/1024,1267/4096⟩,⟨5/32,3/16⟩,⟨253/256,2025/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart406 : Tree := centroidTree%
  "63643 63641 a F s F a F s F a"
private theorem mesh91to92LowPart406_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart406 ⟨⟨315/1024,1267/4096⟩,⟨5/32,3/16⟩,⟨2025/2048,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart404 : Tree := .split .s mesh91to92LowPart405 mesh91to92LowPart406
private theorem mesh91to92LowPart404_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart404 ⟨⟨315/1024,1267/4096⟩,⟨5/32,3/16⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart405_ok,mesh91to92LowPart406_ok⟩

private def mesh91to92LowPart407 : Tree := centroidTree%
  "63627 63623 a 63627 F a s 63619 63614 a F s a F s"
private theorem mesh91to92LowPart407_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart407 ⟨⟨1267/4096,637/2048⟩,⟨5/32,3/16⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart403 : Tree := .split .a mesh91to92LowPart404 mesh91to92LowPart407
private theorem mesh91to92LowPart403_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart403 ⟨⟨315/1024,637/2048⟩,⟨5/32,3/16⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart404_ok,mesh91to92LowPart407_ok⟩

private def mesh91to92LowPart401 : Tree := .split .r mesh91to92LowPart402 mesh91to92LowPart403
private theorem mesh91to92LowPart401_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart401 ⟨⟨315/1024,637/2048⟩,⟨1/8,3/16⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart402_ok,mesh91to92LowPart403_ok⟩

private def mesh91to92LowPart408 : Tree := centroidTree%
  "6861944991"
private theorem mesh91to92LowPart408_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart408 ⟨⟨315/1024,637/2048⟩,⟨3/16,1/4⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart400 : Tree := .split .r mesh91to92LowPart401 mesh91to92LowPart408
private theorem mesh91to92LowPart400_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart400 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart401_ok,mesh91to92LowPart408_ok⟩

private def mesh91to92LowPart409 : Tree := centroidTree%
  "F 6828390551 r F 6845167759 r a F 6845167766 r F 6845167758 r a s F 6861944966 r F 6878722174 r a F 6861944965 r F 6878722173 r a s a"
private theorem mesh91to92LowPart409_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart409 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨1013/1024,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart399 : Tree := .split .s mesh91to92LowPart400 mesh91to92LowPart409
private theorem mesh91to92LowPart399_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart399 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart400_ok,mesh91to92LowPart409_ok⟩

private def mesh91to92LowPart410 : Tree := centroidTree%
  "F 6861944951 r 63603 a 63610 63602 a s 63594 63585 a 63593 63584 a s a 63609 63601 a 63608 63600 a s 63592 63583 a 63591 63582 a s a"
  "s"
private theorem mesh91to92LowPart410_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart410 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart398 : Tree := .split .a mesh91to92LowPart399 mesh91to92LowPart410
private theorem mesh91to92LowPart398_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart398 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart399_ok,mesh91to92LowPart410_ok⟩

private def mesh91to92LowPart413 : Tree := centroidTree%
  "F 6845167766 r F 6861944973 r a F 6861944981 r F 6861944972 r a s F 6878722180 r 63616 a 63623 63615 a s a"
private theorem mesh91to92LowPart413_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart413 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨507/512,1015/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart414 : Tree := centroidTree%
  "F 6861944980 r F 6878722187 r a F 6878722195 r F 6878722186 r a s 63623 63614 a 63622 63613 a s a"
private theorem mesh91to92LowPart414_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart414 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨1015/1024,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart412 : Tree := .split .s mesh91to92LowPart413 mesh91to92LowPart414
private theorem mesh91to92LowPart412_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart412 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart413_ok,mesh91to92LowPart414_ok⟩

private def mesh91to92LowPart415 : Tree := centroidTree%
  "63607 63599 a 63606 63598 a s 63590 63581 a 63589 63581 a s a 63605 63597 a 63604 63596 a s 63588 63580 a 63587 63579 a s a s"
private theorem mesh91to92LowPart415_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart415 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart411 : Tree := .split .a mesh91to92LowPart412 mesh91to92LowPart415
private theorem mesh91to92LowPart411_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart411 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart412_ok,mesh91to92LowPart415_ok⟩

private def mesh91to92LowPart397 : Tree := .split .s mesh91to92LowPart398 mesh91to92LowPart411
private theorem mesh91to92LowPart397_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart397 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart398_ok,mesh91to92LowPart411_ok⟩

private def mesh91to92LowPart395 : Tree := .split .r mesh91to92LowPart396 mesh91to92LowPart397
private theorem mesh91to92LowPart395_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart395 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart396_ok,mesh91to92LowPart397_ok⟩

private def mesh91to92LowPart365 : Tree := .split .a mesh91to92LowPart366 mesh91to92LowPart395
private theorem mesh91to92LowPart365_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart365 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart366_ok,mesh91to92LowPart395_ok⟩

private def mesh91to92LowPart307 : Tree := .split .s mesh91to92LowPart308 mesh91to92LowPart365
private theorem mesh91to92LowPart307_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart307 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart308_ok,mesh91to92LowPart365_ok⟩

private def mesh91to92LowPart420 : Tree := centroidTree%
  "F 63584 6845167708 r 63584 6845167708 r s r 63583 s 63576 a F 63567 63559 a 63566 63558 a s r F 63565 63557 a 63564 63556 a s r s"
  "a"
private theorem mesh91to92LowPart420_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart420 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart421 : Tree := centroidTree%
  "F 63550 63541 a 63549 63540 a s r F 63548 63539 a 63549 s r s 63535 a"
private theorem mesh91to92LowPart421_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart421 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart419 : Tree := .split .a mesh91to92LowPart420 mesh91to92LowPart421
private theorem mesh91to92LowPart419_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart419 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart420_ok,mesh91to92LowPart421_ok⟩

private def mesh91to92LowPart423 : Tree := centroidTree%
  "F 63581 63572 a 63580 63571 a s r F 63579 63570 a 63578 63569 a s r s F 63563 63555 a 63562 63554 a s r F 63561 63553 a"
  "63560 63552 a s r s a"
private theorem mesh91to92LowPart423_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart423 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart424 : Tree := centroidTree%
  "63548 63531 a 63546 63529 a s"
private theorem mesh91to92LowPart424_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart424 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart422 : Tree := .split .a mesh91to92LowPart423 mesh91to92LowPart424
private theorem mesh91to92LowPart422_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart422 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart423_ok,mesh91to92LowPart424_ok⟩

private def mesh91to92LowPart418 : Tree := .split .s mesh91to92LowPart419 mesh91to92LowPart422
private theorem mesh91to92LowPart418_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart418 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart419_ok,mesh91to92LowPart422_ok⟩

private def mesh91to92LowPart425 : Tree := centroidTree%
  "63518 63500 a 63516 63498 a s 63514 63496 a 63512 63494 a s s 63483 63465 a 63481 63463 a s 63479 63461 a 63477 63459 a s s a"
private theorem mesh91to92LowPart425_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart425 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart417 : Tree := .split .a mesh91to92LowPart418 mesh91to92LowPart425
private theorem mesh91to92LowPart417_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart417 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart418_ok,mesh91to92LowPart425_ok⟩

private def mesh91to92LowPart427 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart427_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart427 ⟨⟨161/512,21/64⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart429 : Tree := centroidTree%
  "63577 63568 a 63576 63567 a s 63562 a 63575 63566 a 63574 63565 a s 63560 a s 63544 63527 a 63542 63525 a s a 63575 63558 a 63573 63556"
  "a s 63540 63523 a 63538 63521 a s a s"
private theorem mesh91to92LowPart429_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart429 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart430 : Tree := centroidTree%
  "63510 63492 a 63508 63490 a s 63479 a 63506 63488 a 63504 63486 a s 63475 a s"
private theorem mesh91to92LowPart430_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart430 ⟨⟨329/1024,21/64⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart428 : Tree := .split .a mesh91to92LowPart429 mesh91to92LowPart430
private theorem mesh91to92LowPart428_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart428 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart429_ok,mesh91to92LowPart430_ok⟩

private def mesh91to92LowPart426 : Tree := .split .r mesh91to92LowPart427 mesh91to92LowPart428
private theorem mesh91to92LowPart426_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart426 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart427_ok,mesh91to92LowPart428_ok⟩

private def mesh91to92LowPart416 : Tree := .split .s mesh91to92LowPart417 mesh91to92LowPart426
private theorem mesh91to92LowPart416_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart416 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart417_ok,mesh91to92LowPart426_ok⟩

private def mesh91to92LowPart306 : Tree := .split .a mesh91to92LowPart307 mesh91to92LowPart416
private theorem mesh91to92LowPart306_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart306 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart307_ok,mesh91to92LowPart416_ok⟩

private def mesh91to92LowPart432 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart432_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart432 ⟨⟨77/256,21/64⟩,⟨0,1/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart439 : Tree := centroidTree%
  "F 6794836182 r F 6811613389 r a F 6811613397 r F 6811613389 r a s F 6828390597 r F 6828390588 r a F 6828390596 r F 6845167804 r a s a"
private theorem mesh91to92LowPart439_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart439 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨127/128,1017/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart440 : Tree := centroidTree%
  "F 6811613396 r F 6828390604 r a F 6828390611 r F 6828390603 r a s F 6828390595 r F 6845167803 r a F 6845167810 r F 6861945018 r a s a"
private theorem mesh91to92LowPart440_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart440 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨1017/1024,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart438 : Tree := .split .s mesh91to92LowPart439 mesh91to92LowPart440
private theorem mesh91to92LowPart438_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart438 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart439_ok,mesh91to92LowPart440_ok⟩

private def mesh91to92LowPart442 : Tree := centroidTree%
  "F 6845167796 r F 6861945003 r a F 6845167795 r F 6861945003 r a s F 6861944995 r F 6861944986 r a F 6878722210 r F 6878722201 r a s a"
private theorem mesh91to92LowPart442_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart442 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,1017/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart443 : Tree := centroidTree%
  "F 6861945010 r F 6878722218 r a F 6861945009 r F 6878722217 r a s F 6878722209 r F 6878722200 r a F 6895499424 r F 6895499416 r a s a"
private theorem mesh91to92LowPart443_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart443 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨1017/1024,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart441 : Tree := .split .s mesh91to92LowPart442 mesh91to92LowPart443
private theorem mesh91to92LowPart441_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart441 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart442_ok,mesh91to92LowPart443_ok⟩

private def mesh91to92LowPart437 : Tree := .split .a mesh91to92LowPart438 mesh91to92LowPart441
private theorem mesh91to92LowPart437_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart437 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart438_ok,mesh91to92LowPart441_ok⟩

private def mesh91to92LowPart446 : Tree := centroidTree%
  "F 6828390610 r F 6845167818 r a F 6828390609 r F 6845167817 r a s F 6845167809 r F 6861945017 r a F 6861945024 r F 6861945016 r a s a"
private theorem mesh91to92LowPart446_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart446 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart447 : Tree := centroidTree%
  "F 6845167824 r F 6861945032 r a F 6845167824 r F 6861945031 r a s F 6861945023 r F 6878722231 r a F 6878722239 r F 6878722230 r a s a"
private theorem mesh91to92LowPart447_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart447 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart445 : Tree := .split .s mesh91to92LowPart446 mesh91to92LowPart447
private theorem mesh91to92LowPart445_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart445 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart446_ok,mesh91to92LowPart447_ok⟩

private def mesh91to92LowPart449 : Tree := centroidTree%
  "F 6878722224 r F 6895499432 r a F 6878722223 r F 6895499431 r a s F 6895499423 r F 6895499415 r a F 6912276638 r 63642 a s a"
private theorem mesh91to92LowPart449_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart449 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart450 : Tree := centroidTree%
  "F 6895499438 r F 6912276646 r a F 6895499438 r F 6912276645 r a s 63649 63641 a 63648 63640 a s a"
private theorem mesh91to92LowPart450_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart450 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart448 : Tree := .split .s mesh91to92LowPart449 mesh91to92LowPart450
private theorem mesh91to92LowPart448_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart448 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart449_ok,mesh91to92LowPart450_ok⟩

private def mesh91to92LowPart444 : Tree := .split .a mesh91to92LowPart445 mesh91to92LowPart448
private theorem mesh91to92LowPart444_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart444 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart445_ok,mesh91to92LowPart448_ok⟩

private def mesh91to92LowPart436 : Tree := .split .s mesh91to92LowPart437 mesh91to92LowPart444
private theorem mesh91to92LowPart436_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart436 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart437_ok,mesh91to92LowPart444_ok⟩

private def mesh91to92LowPart453 : Tree := centroidTree%
  "F 6878722194 r 63629 a F 6895499409 r 63628 a s 63621 63612 a 63620 63611 a s a 63636 63627 a 63635 63626 a s 63619 63610 a 63618 63609 a"
  "s a s"
private theorem mesh91to92LowPart453_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart453 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart454 : Tree := centroidTree%
  "63603 63595 a 63603 63594 a s 63588 a 63602 63593 a 63601 63592 a s 63586 a s"
private theorem mesh91to92LowPart454_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart454 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart452 : Tree := .split .a mesh91to92LowPart453 mesh91to92LowPart454
private theorem mesh91to92LowPart452_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart452 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart453_ok,mesh91to92LowPart454_ok⟩

private def mesh91to92LowPart455 : Tree := centroidTree%
  "63634 63625 a 63633 63625 a s 63617 63608 a 63616 63607 a s a 63632 63624 a 63631 63623 a s 63615 63606 a 63614 63605 a s a s 63600"
  "63591 a 63601 s 63584 a 63600 63583 a s a"
private theorem mesh91to92LowPart455_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart455 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart451 : Tree := .split .s mesh91to92LowPart452 mesh91to92LowPart455
private theorem mesh91to92LowPart451_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart451 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart452_ok,mesh91to92LowPart455_ok⟩

private def mesh91to92LowPart435 : Tree := .split .a mesh91to92LowPart436 mesh91to92LowPart451
private theorem mesh91to92LowPart435_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart435 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart436_ok,mesh91to92LowPart451_ok⟩

private def mesh91to92LowPart460 : Tree := centroidTree%
  "F 6861945039 r F 6861945030 r a F 6861945038 r F 6878722245 r a s F 6878722238 r F 6895499445 r a F 6895499453 r F 6912276660 r a s a"
private theorem mesh91to92LowPart460_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart460 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨255/256,1021/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart461 : Tree := centroidTree%
  "F 6878722253 r F 6878722244 r a 6878722252 6895499459 a s F 6895499452 r 6912276659 a 6912276667 6929053874 a s a"
private theorem mesh91to92LowPart461_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart461 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨1021/1024,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart459 : Tree := .split .s mesh91to92LowPart460 mesh91to92LowPart461
private theorem mesh91to92LowPart459_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart459 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart460_ok,mesh91to92LowPart461_ok⟩

private def mesh91to92LowPart462 : Tree := centroidTree%
  "F 6912276653 r F 6929053860 r a F 6912276652 r 63655 a s 63647 63639 a 63647 63638 a s a 6929053867 63654 a 6945831084 s 63646 63637 a 6962608283 s a"
  "s"
private theorem mesh91to92LowPart462_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart462 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart458 : Tree := .split .a mesh91to92LowPart459 mesh91to92LowPart462
private theorem mesh91to92LowPart458_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart458 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart459_ok,mesh91to92LowPart462_ok⟩

private def mesh91to92LowPart463 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart463_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart463 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart457 : Tree := .split .s mesh91to92LowPart458 mesh91to92LowPart463
private theorem mesh91to92LowPart457_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart457 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart458_ok,mesh91to92LowPart463_ok⟩

private def mesh91to92LowPart464 : Tree := centroidTree%
  "63630 63622 a 63629 63621 a s 63613 63604 a 63614 s a 6996162698 63613 a s 63598 63581 a 63596 F a s a F s"
private theorem mesh91to92LowPart464_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart464 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart456 : Tree := .split .a mesh91to92LowPart457 mesh91to92LowPart464
private theorem mesh91to92LowPart456_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart456 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart457_ok,mesh91to92LowPart464_ok⟩

private def mesh91to92LowPart434 : Tree := .split .s mesh91to92LowPart435 mesh91to92LowPart456
private theorem mesh91to92LowPart434_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart434 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart435_ok,mesh91to92LowPart456_ok⟩

private def mesh91to92LowPart466 : Tree := centroidTree%
  "63571 63554 a 63569 63552 a s 63536 63519 a 63534 63517 a s a 63567 63550 a 63565 63548 a s 63532 63515 a 63530 63513 a s a s 63506"
  "63504 s 63471 a 63502 63467 a s a"
private theorem mesh91to92LowPart466_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart466 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart467 : Tree := centroidTree%
  "63563 63546 a F s 7264598057 a F s 63498 F a F s a"
private theorem mesh91to92LowPart467_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart467 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart465 : Tree := .split .s mesh91to92LowPart466 mesh91to92LowPart467
private theorem mesh91to92LowPart465_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart465 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart466_ok,mesh91to92LowPart467_ok⟩

private def mesh91to92LowPart433 : Tree := .split .a mesh91to92LowPart434 mesh91to92LowPart465
private theorem mesh91to92LowPart433_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart433 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart434_ok,mesh91to92LowPart465_ok⟩

private def mesh91to92LowPart431 : Tree := .split .r mesh91to92LowPart432 mesh91to92LowPart433
private theorem mesh91to92LowPart431_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart431 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart432_ok,mesh91to92LowPart433_ok⟩

private def mesh91to92LowPart305 : Tree := .split .s mesh91to92LowPart306 mesh91to92LowPart431
private theorem mesh91to92LowPart305_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart305 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart306_ok,mesh91to92LowPart431_ok⟩

private def mesh91to92LowPart468 : Tree := centroidTree%
  "7600142623"
private theorem mesh91to92LowPart468_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart468 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart304 : Tree := .split .r mesh91to92LowPart305 mesh91to92LowPart468
private theorem mesh91to92LowPart304_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart304 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart305_ok,mesh91to92LowPart468_ok⟩

private def mesh91to92LowPart469 : Tree := centroidTree%
  "F"
private theorem mesh91to92LowPart469_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart469 ⟨⟨77/256,21/64⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart303 : Tree := .split .r mesh91to92LowPart304 mesh91to92LowPart469
private theorem mesh91to92LowPart303_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart303 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart304_ok,mesh91to92LowPart469_ok⟩

private def mesh91to92LowPart265 : Tree := .split .a mesh91to92LowPart266 mesh91to92LowPart303
private theorem mesh91to92LowPart265_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart265 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart266_ok,mesh91to92LowPart303_ok⟩

private def mesh91to92LowPart159 : Tree := .split .s mesh91to92LowPart160 mesh91to92LowPart265
private theorem mesh91to92LowPart159_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart159 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart160_ok,mesh91to92LowPart265_ok⟩

private def mesh91to92LowPart157 : Tree := .split .a mesh91to92LowPart158 mesh91to92LowPart159
private theorem mesh91to92LowPart157_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart157 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart158_ok,mesh91to92LowPart159_ok⟩

private def mesh91to92LowPart155 : Tree := .split .s mesh91to92LowPart156 mesh91to92LowPart157
private theorem mesh91to92LowPart155_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart155 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart156_ok,mesh91to92LowPart157_ok⟩

private def mesh91to92LowPart475 : Tree := centroidTree%
  "6660618324 6710949822 6727726970 6744504177 6727726948 6761281345 a s 33613789 r s a a"
private theorem mesh91to92LowPart475_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart475 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart477 : Tree := centroidTree%
  "6694172740 6677395499 6727727080 a s"
private theorem mesh91to92LowPart477_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart477 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart479 : Tree := centroidTree%
  "6744504236 6761281375 6778058557 a 33613619 r 6778058587 6778058547 6794835746 a 6778058547 6794835746 a r 6794835761 63268 a 6794835761 63268 a r s a 33613534 r s a"
private theorem mesh91to92LowPart479_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart479 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart481 : Tree := centroidTree%
  "6727727003 6761281401 a 33613449 r 6761281430 6778058612 a 33613364 r s"
private theorem mesh91to92LowPart481_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart481 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart484 : Tree := centroidTree%
  "6761281362 6794835776 a 6778058575 6794835774 a s 3 63281 63272 a 63282 s r 63281 s 63265 a a 6794835789 3 6794835787 63307 63299 a s r s 63296 a 63278 63261"
  "a 63276 63258 a s a s"
private theorem mesh91to92LowPart484_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart484 ⟨⟨357/1024,91/256⟩,⟨0,1/4⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart486 : Tree := centroidTree%
  "6761281362 6794835776 a 6778058575 6794835774 a s 63281 63272 a 63282 s 63281 s 63265 a a 6794835789 6794835787 63307 63299 a s s 63293 63285 a 63294 s 63293 s a"
  "63278 63261 a 63276 63258 a s a s 6861944671 r"
private theorem mesh91to92LowPart486_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart486 ⟨⟨357/1024,91/256⟩,⟨1/4,3/8⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart487 : Tree := centroidTree%
  "62872"
private theorem mesh91to92LowPart487_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart487 ⟨⟨357/1024,91/256⟩,⟨3/8,1/2⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart485 : Tree := .split .r mesh91to92LowPart486 mesh91to92LowPart487
private theorem mesh91to92LowPart485_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart485 ⟨⟨357/1024,91/256⟩,⟨1/4,1/2⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart486_ok,mesh91to92LowPart487_ok⟩

private def mesh91to92LowPart483 : Tree := .split .r mesh91to92LowPart484 mesh91to92LowPart485
private theorem mesh91to92LowPart483_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart483 ⟨⟨357/1024,91/256⟩,⟨0,1/2⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart484_ok,mesh91to92LowPart485_ok⟩

private def mesh91to92LowPart488 : Tree := centroidTree%
  "33613449"
private theorem mesh91to92LowPart488_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart488 ⟨⟨357/1024,91/256⟩,⟨1/2,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart482 : Tree := .split .r mesh91to92LowPart483 mesh91to92LowPart488
private theorem mesh91to92LowPart482_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart482 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart483_ok,mesh91to92LowPart488_ok⟩

private def mesh91to92LowPart480 : Tree := .split .a mesh91to92LowPart481 mesh91to92LowPart482
private theorem mesh91to92LowPart480_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart480 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart481_ok,mesh91to92LowPart482_ok⟩

private def mesh91to92LowPart478 : Tree := .split .s mesh91to92LowPart479 mesh91to92LowPart480
private theorem mesh91to92LowPart478_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart478 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart479_ok,mesh91to92LowPart480_ok⟩

private def mesh91to92LowPart476 : Tree := .split .a mesh91to92LowPart477 mesh91to92LowPart478
private theorem mesh91to92LowPart476_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart476 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart477_ok,mesh91to92LowPart478_ok⟩

private def mesh91to92LowPart474 : Tree := .split .s mesh91to92LowPart475 mesh91to92LowPart476
private theorem mesh91to92LowPart474_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart474 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart475_ok,mesh91to92LowPart476_ok⟩

private def mesh91to92LowPart493 : Tree := centroidTree%
  "6761281334 6761281320 6778058501 a 33613874 r s"
private theorem mesh91to92LowPart493_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart493 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart495 : Tree := centroidTree%
  "6778058467 63202 s 33613958 r 6794835666 63187 s 6794835666 63187 s r 63185 s 33613958 r a"
private theorem mesh91to92LowPart495_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart495 ⟨⟨371/1024,749/2048⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart496 : Tree := centroidTree%
  "63172 63155 a 63170 63152 a s 63172 63155 a 63170 63152 a s r 63167 63150 a 63165 63147 a s 63167 63150 a 63165 63147 a s r s 33613958"
  "r"
private theorem mesh91to92LowPart496_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart496 ⟨⟨749/2048,189/512⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart494 : Tree := .split .a mesh91to92LowPart495 mesh91to92LowPart496
private theorem mesh91to92LowPart494_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart494 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart495_ok,mesh91to92LowPart496_ok⟩

private def mesh91to92LowPart492 : Tree := .split .a mesh91to92LowPart493 mesh91to92LowPart494
private theorem mesh91to92LowPart492_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart492 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart493_ok,mesh91to92LowPart494_ok⟩

private def mesh91to92LowPart498 : Tree := centroidTree%
  "6778058527 6778058509 6794835721 63242 s 6794835721 6794835718 s r s a 6794835708 6794835706 s 6794835708 6794835706 s r 63227 s 63215 a a 33613789 r"
private theorem mesh91to92LowPart498_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart498 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart500 : Tree := centroidTree%
  "63197 63180 a 63195 63177 a s 63197 63180 a 63195 63177 a s r 63192 63175 a 63190 63172 a s 63192 63175 a 63190 63172 a s r s 33613789"
  "r"
private theorem mesh91to92LowPart500_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart500 ⟨⟨371/1024,749/2048⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart501 : Tree := centroidTree%
  "63162 63145 a 63160 63142 a s 63162 63145 a 63160 63142 a s r 63162 63157 63140 a 63159 s r s 33613789 r"
private theorem mesh91to92LowPart501_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart501 ⟨⟨749/2048,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart499 : Tree := .split .a mesh91to92LowPart500 mesh91to92LowPart501
private theorem mesh91to92LowPart499_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart499 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart500_ok,mesh91to92LowPart501_ok⟩

private def mesh91to92LowPart497 : Tree := .split .a mesh91to92LowPart498 mesh91to92LowPart499
private theorem mesh91to92LowPart497_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart497 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart498_ok,mesh91to92LowPart499_ok⟩

private def mesh91to92LowPart491 : Tree := .split .s mesh91to92LowPart492 mesh91to92LowPart497
private theorem mesh91to92LowPart491_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart491 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart492_ok,mesh91to92LowPart497_ok⟩

private def mesh91to92LowPart503 : Tree := centroidTree%
  "63137 63120 a 63135 63117 a s 63137 63120 a 63135 63117 a s r 63132 63114 a 63134 s 63132 63114 a 63134 s r s 33613958 r 63132 s 63107"
  "63097 s a"
private theorem mesh91to92LowPart503_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart503 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart504 : Tree := centroidTree%
  "63071 63036 a 63066 63031 a s 33613958 r 63061 63026 a 63056 63020 a s 33613789 r s"
private theorem mesh91to92LowPart504_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart504 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart502 : Tree := .split .a mesh91to92LowPart503 mesh91to92LowPart504
private theorem mesh91to92LowPart502_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart502 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart503_ok,mesh91to92LowPart504_ok⟩

private def mesh91to92LowPart490 : Tree := .split .a mesh91to92LowPart491 mesh91to92LowPart502
private theorem mesh91to92LowPart490_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart490 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart491_ok,mesh91to92LowPart502_ok⟩

private def mesh91to92LowPart509 : Tree := centroidTree%
  "6794835733 63255 s 6794835733 63255 s r 63253 s 33613619 r 63240 33613619 r a"
private theorem mesh91to92LowPart509_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart509 ⟨⟨91/256,735/2048⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart510 : Tree := centroidTree%
  "63223 63205 a 63220 63203 a s 63223 63205 a 63220 63203 a s r 63218 63200 a 63215 63198 a s 63218 63200 a 63215 63198 a s r s 33613619"
  "r"
private theorem mesh91to92LowPart510_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart510 ⟨⟨735/2048,371/1024⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart508 : Tree := .split .a mesh91to92LowPart509 mesh91to92LowPart510
private theorem mesh91to92LowPart508_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart508 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart509_ok,mesh91to92LowPart510_ok⟩

private def mesh91to92LowPart511 : Tree := centroidTree%
  "63187 63170 a 63185 63167 a s 63187 63170 a 63185 63167 a s r 63187 s 33613619 r 63157 a"
private theorem mesh91to92LowPart511_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart511 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart507 : Tree := .split .a mesh91to92LowPart508 mesh91to92LowPart511
private theorem mesh91to92LowPart507_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart507 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart508_ok,mesh91to92LowPart511_ok⟩

private def mesh91to92LowPart514 : Tree := centroidTree%
  "63248 63230 a 63246 63228 a s 63248 63230 a 63246 63228 a s r 63243 63226 a 63241 63223 a s 63243 63226 a 63241 63223 a s r s 33613449"
  "r"
private theorem mesh91to92LowPart514_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart514 ⟨⟨91/256,735/2048⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart515 : Tree := centroidTree%
  "63213 63195 a 63215 s 63213 63195 a 63211 63193 a s r 63213 s 33613449 r"
private theorem mesh91to92LowPart515_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart515 ⟨⟨735/2048,371/1024⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart513 : Tree := .split .a mesh91to92LowPart514 mesh91to92LowPart515
private theorem mesh91to92LowPart513_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart513 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart514_ok,mesh91to92LowPart515_ok⟩

private def mesh91to92LowPart516 : Tree := centroidTree%
  "63182 63147 a 63178 63142 a s 33613449 r"
private theorem mesh91to92LowPart516_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart516 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart512 : Tree := .split .a mesh91to92LowPart513 mesh91to92LowPart516
private theorem mesh91to92LowPart512_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart512 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart513_ok,mesh91to92LowPart516_ok⟩

private def mesh91to92LowPart506 : Tree := .split .s mesh91to92LowPart507 mesh91to92LowPart512
private theorem mesh91to92LowPart506_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart506 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart507_ok,mesh91to92LowPart512_ok⟩

private def mesh91to92LowPart517 : Tree := centroidTree%
  "63122 63086 a 63117 63081 a s 33613619 r 63112 63076 a 63107 63071 a s 33613449 r s 63051 63015 a 63055 s 33613619 r 63050 s a"
private theorem mesh91to92LowPart517_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart517 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart505 : Tree := .split .a mesh91to92LowPart506 mesh91to92LowPart517
private theorem mesh91to92LowPart505_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart505 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart506_ok,mesh91to92LowPart517_ok⟩

private def mesh91to92LowPart489 : Tree := .split .s mesh91to92LowPart490 mesh91to92LowPart505
private theorem mesh91to92LowPart489_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart489 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart490_ok,mesh91to92LowPart505_ok⟩

private def mesh91to92LowPart473 : Tree := .split .a mesh91to92LowPart474 mesh91to92LowPart489
private theorem mesh91to92LowPart473_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart473 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart474_ok,mesh91to92LowPart489_ok⟩

private def mesh91to92LowPart522 : Tree := centroidTree%
  "6710949923 6744504347 s"
private theorem mesh91to92LowPart522_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart522 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart523 : Tree := centroidTree%
  "6744504287 6727727058 6761281456 a s 33613279 r 6761281486 6778058668 a 33613108 r 6778058698 6794835875 3 6794835873 6794835872 s r s 6794835875 r 6794835858 3 63377 63369 a 63376 63368 a s r"
  "s 6811613074 r a a 33613022 r s s"
private theorem mesh91to92LowPart523_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart523 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart521 : Tree := .split .a mesh91to92LowPart522 mesh91to92LowPart523
private theorem mesh91to92LowPart521_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart521 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart522_ok,mesh91to92LowPart523_ok⟩

private def mesh91to92LowPart528 : Tree := centroidTree%
  "6778058642 6778058603 6794835817 s 6794835802 3 6794835800 63322 s r s a a 6778058633 6794835832 3 6794835830 6794835829 s r s a 3 63336 63328 a 63335 63327 a s r 63336"
  "s 63321 a a s"
private theorem mesh91to92LowPart528_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart528 ⟨⟨175/512,357/1024⟩,⟨0,1/4⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart529 : Tree := centroidTree%
  "6778058642 6778058603 6794835817 s 6794835802 6794835800 63322 s s a a 6761281417 6794835832 a 6778058631 6794835830 a s 6811613031 63321 a 6828390244 63319 a s a s 6845167515 r 62712 r"
private theorem mesh91to92LowPart529_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart529 ⟨⟨175/512,357/1024⟩,⟨1/4,1/2⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart527 : Tree := .split .r mesh91to92LowPart528 mesh91to92LowPart529
private theorem mesh91to92LowPart527_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart527 ⟨⟨175/512,357/1024⟩,⟨0,1/2⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart528_ok,mesh91to92LowPart529_ok⟩

private def mesh91to92LowPart530 : Tree := centroidTree%
  "33613279"
private theorem mesh91to92LowPart530_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart530 ⟨⟨175/512,357/1024⟩,⟨1/2,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart526 : Tree := .split .r mesh91to92LowPart527 mesh91to92LowPart530
private theorem mesh91to92LowPart526_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart526 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart527_ok,mesh91to92LowPart530_ok⟩

private def mesh91to92LowPart531 : Tree := centroidTree%
  "63308 63304 s 33613279 r 63291 a 63274 63256 a 63271 63254 a s 63274 63256 a 63271 63254 a s r 63269 63251 a 63267 63249 a s 6945830693 r s"
  "33613279 r a"
private theorem mesh91to92LowPart531_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart531 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart525 : Tree := .split .a mesh91to92LowPart526 mesh91to92LowPart531
private theorem mesh91to92LowPart525_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart525 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart526_ok,mesh91to92LowPart531_ok⟩

private def mesh91to92LowPart535 : Tree := centroidTree%
  "6794835845 3 6794835843 63363 63355 a s r s 6811613061 r 3 63362 63354 a 63363 s r 63362 s 6828390272 r s 3 63349 63341 a 63348 63339 a s r"
  "63349 s 6828390259 r 63347 s a"
private theorem mesh91to92LowPart535_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart535 ⟨⟨175/512,707/2048⟩,⟨0,1/2⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart536 : Tree := centroidTree%
  "63334 63317 a 63332 63314 a s 6861944679 r 63330 63312 a 63327 63310 a s 6895499106 r s"
private theorem mesh91to92LowPart536_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart536 ⟨⟨707/2048,357/1024⟩,⟨0,1/2⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart534 : Tree := .split .a mesh91to92LowPart535 mesh91to92LowPart536
private theorem mesh91to92LowPart534_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart534 ⟨⟨175/512,357/1024⟩,⟨0,1/2⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart535_ok,mesh91to92LowPart536_ok⟩

private def mesh91to92LowPart537 : Tree := centroidTree%
  "33613108"
private theorem mesh91to92LowPart537_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart537 ⟨⟨175/512,357/1024⟩,⟨1/2,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart533 : Tree := .split .r mesh91to92LowPart534 mesh91to92LowPart537
private theorem mesh91to92LowPart533_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart533 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart534_ok,mesh91to92LowPart537_ok⟩

private def mesh91to92LowPart538 : Tree := centroidTree%
  "63299 63282 a 63297 63279 a s 6929053508 r 63295 63277 a 63292 63275 a s 6962607935 r s 33613108 r 63264 63247 a 63266 s 6979385121 r 63264 s 33613108 r"
  "a"
private theorem mesh91to92LowPart538_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart538 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart532 : Tree := .split .a mesh91to92LowPart533 mesh91to92LowPart538
private theorem mesh91to92LowPart532_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart532 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart533_ok,mesh91to92LowPart538_ok⟩

private def mesh91to92LowPart524 : Tree := .split .s mesh91to92LowPart525 mesh91to92LowPart532
private theorem mesh91to92LowPart524_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart524 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart525_ok,mesh91to92LowPart532_ok⟩

private def mesh91to92LowPart520 : Tree := .split .a mesh91to92LowPart521 mesh91to92LowPart524
private theorem mesh91to92LowPart520_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart520 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart521_ok,mesh91to92LowPart524_ok⟩

private def mesh91to92LowPart542 : Tree := centroidTree%
  "6744504330 6761281512 a 6761281542 6778058724 6778058717 6794835916 a s 6794835940 r a s 33612936 r"
private theorem mesh91to92LowPart542_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart542 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart546 : Tree := centroidTree%
  "6778058689 6794835888 3 6794835886 63407 63398 a s r s a 3 63392 63384 a 63391 63383 a s r 3 63390 63382 a 63389 63381 a s r s 3 63375"
  "63366 a 63376 s r 63375 s a a"
private theorem mesh91to92LowPart546_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart546 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨123/128,493/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart547 : Tree := centroidTree%
  "6794835901 3 6794835899 63420 63411 a s r s 3 63405 63397 a 63404 63396 a s r 3 63403 63395 a 63402 63394 a s r s a 3 63388 63379"
  "a 63389 s r 63388 s 63373 a a"
private theorem mesh91to92LowPart547_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart547 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨493/512,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart545 : Tree := .split .s mesh91to92LowPart546 mesh91to92LowPart547
private theorem mesh91to92LowPart545_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart545 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart546_ok,mesh91to92LowPart547_ok⟩

private def mesh91to92LowPart548 : Tree := centroidTree%
  "6811613126 6845167523 a 6861944778 s"
private theorem mesh91to92LowPart548_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart548 ⟨⟨343/1024,175/512⟩,⟨1/4,1/2⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart544 : Tree := .split .r mesh91to92LowPart545 mesh91to92LowPart548
private theorem mesh91to92LowPart544_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart544 ⟨⟨343/1024,175/512⟩,⟨0,1/2⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart545_ok,mesh91to92LowPart548_ok⟩

private def mesh91to92LowPart549 : Tree := centroidTree%
  "33612936"
private theorem mesh91to92LowPart549_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart549 ⟨⟨343/1024,175/512⟩,⟨1/2,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart543 : Tree := .split .r mesh91to92LowPart544 mesh91to92LowPart549
private theorem mesh91to92LowPart543_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart543 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart544_ok,mesh91to92LowPart549_ok⟩

private def mesh91to92LowPart541 : Tree := .split .a mesh91to92LowPart542 mesh91to92LowPart543
private theorem mesh91to92LowPart541_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart541 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart542_ok,mesh91to92LowPart543_ok⟩

private def mesh91to92LowPart554 : Tree := centroidTree%
  "6778058754 6794835931 3 6794835929 63450 63441 a s r s 3 6794835914 6794835913 s r 3 63434 63425 a 63433 63424 a s r s a a"
private theorem mesh91to92LowPart554_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart554 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨247/256,495/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart556 : Tree := centroidTree%
  "6778058745 6794835944 3 6794835940 63455 a 63463 63454 a s r s a"
private theorem mesh91to92LowPart556_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart556 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨495/512,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart557 : Tree := centroidTree%
  "3 63449 63440 a 63448 63439 a s r F 63447 63438 a 63446 63437 a s r s 3 63431 63423 a 63430 63422 a s r F 63429 63421 a"
  "63428 63420 a s r s a"
private theorem mesh91to92LowPart557_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart557 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨495/512,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart555 : Tree := .split .a mesh91to92LowPart556 mesh91to92LowPart557
private theorem mesh91to92LowPart555_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart555 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨495/512,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart556_ok,mesh91to92LowPart557_ok⟩

private def mesh91to92LowPart553 : Tree := .split .s mesh91to92LowPart554 mesh91to92LowPart555
private theorem mesh91to92LowPart553_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart553 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart554_ok,mesh91to92LowPart555_ok⟩

private def mesh91to92LowPart558 : Tree := centroidTree%
  "6845167626"
private theorem mesh91to92LowPart558_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart558 ⟨⟨21/64,343/1024⟩,⟨1/4,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart552 : Tree := .split .r mesh91to92LowPart553 mesh91to92LowPart558
private theorem mesh91to92LowPart552_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart552 ⟨⟨21/64,343/1024⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart553_ok,mesh91to92LowPart558_ok⟩

private def mesh91to92LowPart559 : Tree := centroidTree%
  "33612764"
private theorem mesh91to92LowPart559_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart559 ⟨⟨21/64,343/1024⟩,⟨1/2,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart551 : Tree := .split .r mesh91to92LowPart552 mesh91to92LowPart559
private theorem mesh91to92LowPart551_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart551 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart552_ok,mesh91to92LowPart559_ok⟩

private def mesh91to92LowPart562 : Tree := centroidTree%
  "3 63418 63410 a 63417 63409 a s r 3 63416 63408 a 63415 63407 a s r s 6828390329 r 63416 6861944756 r s 63403 63401 s 6861944743 r 63399 s"
  "a"
private theorem mesh91to92LowPart562_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart562 ⟨⟨343/1024,693/2048⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart563 : Tree := centroidTree%
  "63386 63369 a 63384 63366 a s 6895499162 r 63382 63364 a 63379 63362 a s 6945830806 r s"
private theorem mesh91to92LowPart563_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart563 ⟨⟨693/2048,175/512⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart561 : Tree := .split .a mesh91to92LowPart562 mesh91to92LowPart563
private theorem mesh91to92LowPart561_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart561 ⟨⟨343/1024,175/512⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart562_ok,mesh91to92LowPart563_ok⟩

private def mesh91to92LowPart564 : Tree := centroidTree%
  "33612764"
private theorem mesh91to92LowPart564_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart564 ⟨⟨343/1024,175/512⟩,⟨1/2,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart560 : Tree := .split .r mesh91to92LowPart561 mesh91to92LowPart564
private theorem mesh91to92LowPart560_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart560 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart561_ok,mesh91to92LowPart564_ok⟩

private def mesh91to92LowPart550 : Tree := .split .a mesh91to92LowPart551 mesh91to92LowPart560
private theorem mesh91to92LowPart550_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart550 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart551_ok,mesh91to92LowPart560_ok⟩

private def mesh91to92LowPart540 : Tree := .split .s mesh91to92LowPart541 mesh91to92LowPart550
private theorem mesh91to92LowPart540_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart540 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart541_ok,mesh91to92LowPart550_ok⟩

private def mesh91to92LowPart567 : Tree := centroidTree%
  "63360 63343 a 63358 63340 a s 6895499136 r 63356 63338 a 63353 63336 a s 6929053564 r s 63325 63308 a 63323 63305 a s 6945830750 r 63321 63303 a 63318"
  "63301 a s 6979385177 r s a 33612936 r"
private theorem mesh91to92LowPart567_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart567 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart568 : Tree := centroidTree%
  "63295 7012939579 r 63290 s 33612936 r 63260 a"
private theorem mesh91to92LowPart568_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart568 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart566 : Tree := .split .a mesh91to92LowPart567 mesh91to92LowPart568
private theorem mesh91to92LowPart566_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart566 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart567_ok,mesh91to92LowPart568_ok⟩

private def mesh91to92LowPart569 : Tree := centroidTree%
  "63351 63334 a 63349 63331 a s 6962607992 r 63347 63329 a 63344 63327 a s 7012939635 r s 33612764 r 63321 7029716821 r 63316 s 33612764 r a 63285 63250 a"
  "63281 63246 a s 33612764 r a"
private theorem mesh91to92LowPart569_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart569 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart565 : Tree := .split .s mesh91to92LowPart566 mesh91to92LowPart569
private theorem mesh91to92LowPart565_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart565 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart566_ok,mesh91to92LowPart569_ok⟩

private def mesh91to92LowPart539 : Tree := .split .a mesh91to92LowPart540 mesh91to92LowPart565
private theorem mesh91to92LowPart539_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart539 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart540_ok,mesh91to92LowPart565_ok⟩

private def mesh91to92LowPart519 : Tree := .split .s mesh91to92LowPart520 mesh91to92LowPart539
private theorem mesh91to92LowPart519_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart519 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart520_ok,mesh91to92LowPart539_ok⟩

private def mesh91to92LowPart572 : Tree := centroidTree%
  "63239 63221 a 63241 s 63239 63221 a 6962607877 s r 63238 s 33613279 r 63234 s 63208 a 63173 63137 a 63168 63132 a s 33613279 r 63163 63127 a 63158"
  "63123 a s 33613108 r s a"
private theorem mesh91to92LowPart572_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart572 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart573 : Tree := centroidTree%
  "63102 63066 a 63106 s 33613279 r 63101 s 63040 a"
private theorem mesh91to92LowPart573_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart573 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart571 : Tree := .split .a mesh91to92LowPart572 mesh91to92LowPart573
private theorem mesh91to92LowPart571_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart571 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart572_ok,mesh91to92LowPart573_ok⟩

private def mesh91to92LowPart574 : Tree := centroidTree%
  "63224 63189 a 63220 63184 a s 33612936 r 63215 63179 a 63210 63175 a s 33612764 r s 63153 63118 a 63158 s 33612936 r 63153 33612764 r s a 63091"
  "63020 a 63081 63009 a s a"
private theorem mesh91to92LowPart574_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart574 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart570 : Tree := .split .s mesh91to92LowPart571 mesh91to92LowPart574
private theorem mesh91to92LowPart570_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart570 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart571_ok,mesh91to92LowPart574_ok⟩

private def mesh91to92LowPart518 : Tree := .split .a mesh91to92LowPart519 mesh91to92LowPart570
private theorem mesh91to92LowPart518_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart518 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart519_ok,mesh91to92LowPart570_ok⟩

private def mesh91to92LowPart472 : Tree := .split .s mesh91to92LowPart473 mesh91to92LowPart518
private theorem mesh91to92LowPart472_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart472 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart473_ok,mesh91to92LowPart518_ok⟩

private def mesh91to92LowPart576 : Tree := centroidTree%
  "63001 62965 a 62995 62960 a s 33613958 r 63000 s 62989 s 62939 a 62867 62795 a 62856 62784 a s 62845 62772 a 62834 62761 a s s a 62723"
  "62649 a 62732 s 62720 s 62597 a a"
private theorem mesh91to92LowPart576_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart576 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart577 : Tree := centroidTree%
  "62968 62896 a 62958 62885 a s 62947 62874 a 62937 62863 a s s 62823 62750 a 62832 s 62821 s a 62697 62548 a 62674 62524 a s a"
private theorem mesh91to92LowPart577_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart577 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart575 : Tree := .split .s mesh91to92LowPart576 mesh91to92LowPart577
private theorem mesh91to92LowPart575_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart575 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart576_ok,mesh91to92LowPart577_ok⟩

private def mesh91to92LowPart471 : Tree := .split .a mesh91to92LowPart472 mesh91to92LowPart575
private theorem mesh91to92LowPart471_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart471 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart472_ok,mesh91to92LowPart575_ok⟩

private def mesh91to92LowPart589 : Tree := centroidTree%
  "F 6794835957 6794835956 s r F 63477 63468 a 63476 63467 a s r s F 63462 63453 a 63461 63452 a s r F 63460 63451 a 63459 63450 a s"
  "r s a"
private theorem mesh91to92LowPart589_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart589 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨31/32,497/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart590 : Tree := centroidTree%
  "F 63445 63436 a 63443 63435 a s r F 63442 63434 a 63441 63433 a s r s 63429 a"
private theorem mesh91to92LowPart590_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart590 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨31/32,497/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart588 : Tree := .split .a mesh91to92LowPart589 mesh91to92LowPart590
private theorem mesh91to92LowPart588_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart588 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨31/32,497/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart589_ok,mesh91to92LowPart590_ok⟩

private def mesh91to92LowPart592 : Tree := centroidTree%
  "F 63475 63466 a 63474 63465 a s r F 63473 63464 a 63472 63463 a s r s F 63458 63449 a 63457 63448 a s r F 63456 63447 a"
  "63455 63446 a s r s a"
private theorem mesh91to92LowPart592_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart592 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨497/512,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart593 : Tree := centroidTree%
  "63442 63425 a 63440 63423 a s"
private theorem mesh91to92LowPart593_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart593 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨497/512,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart591 : Tree := .split .a mesh91to92LowPart592 mesh91to92LowPart593
private theorem mesh91to92LowPart591_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart591 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨497/512,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart592_ok,mesh91to92LowPart593_ok⟩

private def mesh91to92LowPart587 : Tree := .split .s mesh91to92LowPart588 mesh91to92LowPart591
private theorem mesh91to92LowPart587_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart587 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart588_ok,mesh91to92LowPart591_ok⟩

private def mesh91to92LowPart594 : Tree := centroidTree%
  "63412 63395 a 63410 63392 a s 63408 63390 a 63406 63388 a s s 63377 63360 a 63375 63358 a s 63373 63355 a 63375 s s a"
private theorem mesh91to92LowPart594_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart594 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart586 : Tree := .split .a mesh91to92LowPart587 mesh91to92LowPart594
private theorem mesh91to92LowPart586_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart586 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart587_ok,mesh91to92LowPart594_ok⟩

private def mesh91to92LowPart596 : Tree := centroidTree%
  "F 63471 63462 a 63470 63461 a s r F 63469 63460 a 63468 63459 a s r s 63469 s 63456 63451 s a 63438 63421 a 63436 63419 a s"
  "63434 63417 a 63432 63414 a s s a"
private theorem mesh91to92LowPart596_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart596 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart597 : Tree := centroidTree%
  "63403 63386 a 63401 63384 a s 63399 63382 a 63401 s s 63373 a"
private theorem mesh91to92LowPart597_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart597 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart595 : Tree := .split .a mesh91to92LowPart596 mesh91to92LowPart597
private theorem mesh91to92LowPart595_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart595 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart596_ok,mesh91to92LowPart597_ok⟩

private def mesh91to92LowPart585 : Tree := .split .s mesh91to92LowPart586 mesh91to92LowPart595
private theorem mesh91to92LowPart585_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart585 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart586_ok,mesh91to92LowPart595_ok⟩

private def mesh91to92LowPart598 : Tree := centroidTree%
  "7130380306"
private theorem mesh91to92LowPart598_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart598 ⟨⟨21/64,175/512⟩,⟨1/4,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart584 : Tree := .split .r mesh91to92LowPart585 mesh91to92LowPart598
private theorem mesh91to92LowPart584_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart584 ⟨⟨21/64,175/512⟩,⟨0,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart585_ok,mesh91to92LowPart598_ok⟩

private def mesh91to92LowPart599 : Tree := centroidTree%
  "33612592"
private theorem mesh91to92LowPart599_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart599 ⟨⟨21/64,175/512⟩,⟨1/2,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart583 : Tree := .split .r mesh91to92LowPart584 mesh91to92LowPart599
private theorem mesh91to92LowPart583_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart583 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart584_ok,mesh91to92LowPart599_ok⟩

private def mesh91to92LowPart600 : Tree := centroidTree%
  "63347 7063271279 r 63342 s 33612592 r 63338 33612419 r s 63312 33612592 r 63303 s a 63276 63241 a 63272 63236 a s 33612592 r 63267 63232 a 63263 63227 a"
  "s 33612419 r s a"
private theorem mesh91to92LowPart600_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart600 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart582 : Tree := .split .a mesh91to92LowPart583 mesh91to92LowPart600
private theorem mesh91to92LowPart582_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart582 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart583_ok,mesh91to92LowPart600_ok⟩

private def mesh91to92LowPart606 : Tree := centroidTree%
  "63465 63447 a 63463 63445 a s 63460 63443 a 63458 63441 a s s 63456 63439 a 63454 63437 a s 63452 63435 a 63454 s s s"
private theorem mesh91to92LowPart606_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart606 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart607 : Tree := centroidTree%
  "63430 63412 a 63428 63410 a s 63426 63408 a 63428 s s 63426 s"
private theorem mesh91to92LowPart607_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart607 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart605 : Tree := .split .a mesh91to92LowPart606 mesh91to92LowPart607
private theorem mesh91to92LowPart605_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart605 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart606_ok,mesh91to92LowPart607_ok⟩

private def mesh91to92LowPart608 : Tree := centroidTree%
  "63399 63364 a 63395 63360 a s 63391 63355 a 63386 63351 a s s"
private theorem mesh91to92LowPart608_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart608 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart604 : Tree := .split .a mesh91to92LowPart605 mesh91to92LowPart608
private theorem mesh91to92LowPart604_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart604 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart605_ok,mesh91to92LowPart608_ok⟩

private def mesh91to92LowPart609 : Tree := centroidTree%
  "63329 63294 a 63325 63289 a s 63320 63285 a 63316 63280 a s s 63258 63222 a 63263 s 63258 s a"
private theorem mesh91to92LowPart609_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart609 ⟨⟨175/512,91/256⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart603 : Tree := .split .a mesh91to92LowPart604 mesh91to92LowPart609
private theorem mesh91to92LowPart603_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart603 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart604_ok,mesh91to92LowPart609_ok⟩

private def mesh91to92LowPart610 : Tree := centroidTree%
  "8053127203"
private theorem mesh91to92LowPart610_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart610 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart602 : Tree := .split .r mesh91to92LowPart603 mesh91to92LowPart610
private theorem mesh91to92LowPart602_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart602 ⟨⟨21/64,91/256⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart603_ok,mesh91to92LowPart610_ok⟩

private def mesh91to92LowPart611 : Tree := centroidTree%
  "33612245"
private theorem mesh91to92LowPart611_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart611 ⟨⟨21/64,91/256⟩,⟨1/2,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart601 : Tree := .split .r mesh91to92LowPart602 mesh91to92LowPart611
private theorem mesh91to92LowPart601_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart601 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart602_ok,mesh91to92LowPart611_ok⟩

private def mesh91to92LowPart581 : Tree := .split .s mesh91to92LowPart582 mesh91to92LowPart601
private theorem mesh91to92LowPart581_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart581 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart582_ok,mesh91to92LowPart601_ok⟩

private def mesh91to92LowPart612 : Tree := centroidTree%
  "63205 63170 a 63210 s 33612592 r 63205 33612419 r s 63196 63187 s s 63143 63124 s a 63071 62999 a 63062 62989 a s 63052 62979 a 63042 62968 a"
  "s s a"
private theorem mesh91to92LowPart612_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart612 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart580 : Tree := .split .a mesh91to92LowPart581 mesh91to92LowPart612
private theorem mesh91to92LowPart580_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart580 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart581_ok,mesh91to92LowPart612_ok⟩

private def mesh91to92LowPart617 : Tree := centroidTree%
  "63452 63417 a 63448 63413 a s 63444 63409 a 63440 63405 a s s 63382 63347 a 63378 63342 a s 63374 63338 a 63369 63334 a s s a 63311"
  "63276 a 63316 s 63311 s 63249 a a"
private theorem mesh91to92LowPart617_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart617 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart618 : Tree := centroidTree%
  "63436 63400 a 63432 63396 a s F s 63365 63329 a 63361 F a s F s a 63303 63231 a F s a"
private theorem mesh91to92LowPart618_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart618 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart616 : Tree := .split .s mesh91to92LowPart617 mesh91to92LowPart618
private theorem mesh91to92LowPart616_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart616 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart617_ok,mesh91to92LowPart618_ok⟩

private def mesh91to92LowPart619 : Tree := centroidTree%
  "63177 63105 a 63168 63095 a s F s 63032 62958 a 63041 s F s a"
private theorem mesh91to92LowPart619_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart619 ⟨⟨91/256,49/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart615 : Tree := .split .a mesh91to92LowPart616 mesh91to92LowPart619
private theorem mesh91to92LowPart615_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart615 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart616_ok,mesh91to92LowPart619_ok⟩

private def mesh91to92LowPart620 : Tree := centroidTree%
  "6509623378"
private theorem mesh91to92LowPart620_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart620 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart614 : Tree := .split .r mesh91to92LowPart615 mesh91to92LowPart620
private theorem mesh91to92LowPart614_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart614 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart615_ok,mesh91to92LowPart620_ok⟩

private def mesh91to92LowPart621 : Tree := centroidTree%
  "33611896"
private theorem mesh91to92LowPart621_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart621 ⟨⟨21/64,49/128⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart613 : Tree := .split .r mesh91to92LowPart614 mesh91to92LowPart621
private theorem mesh91to92LowPart613_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart613 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart614_ok,mesh91to92LowPart621_ok⟩

private def mesh91to92LowPart579 : Tree := .split .s mesh91to92LowPart580 mesh91to92LowPart613
private theorem mesh91to92LowPart579_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart579 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart580_ok,mesh91to92LowPart613_ok⟩

private def mesh91to92LowPart622 : Tree := centroidTree%
  "62926 62852 a 62935 s 62925 s 62904 62883 s s 62799 62755 s a 62650 62499 a 62627 62475 a s 62604 62450 a 62580 62426 a s s a"
private theorem mesh91to92LowPart622_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart622 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart578 : Tree := .split .a mesh91to92LowPart579 mesh91to92LowPart622
private theorem mesh91to92LowPart578_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart578 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart579_ok,mesh91to92LowPart622_ok⟩

private def mesh91to92LowPart470 : Tree := .split .s mesh91to92LowPart471 mesh91to92LowPart578
private theorem mesh91to92LowPart470_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart470 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart471_ok,mesh91to92LowPart578_ok⟩

private def mesh91to92LowPart154 : Tree := .split .a mesh91to92LowPart155 mesh91to92LowPart470
private theorem mesh91to92LowPart154_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart154 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart155_ok,mesh91to92LowPart470_ok⟩

private def mesh91to92LowPart10 : Tree := .split .s mesh91to92LowPart11 mesh91to92LowPart154
private theorem mesh91to92LowPart10_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart11_ok,mesh91to92LowPart154_ok⟩

private def mesh91to92LowPart8 : Tree := .split .a mesh91to92LowPart9 mesh91to92LowPart10
private theorem mesh91to92LowPart8_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart9_ok,mesh91to92LowPart10_ok⟩

private def mesh91to92LowPart6 : Tree := .split .s mesh91to92LowPart7 mesh91to92LowPart8
private theorem mesh91to92LowPart6_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart7_ok,mesh91to92LowPart8_ok⟩

private def mesh91to92LowPart627 : Tree := centroidTree%
  "33615206"
private theorem mesh91to92LowPart627_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart627 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart630 : Tree := centroidTree%
  "61614"
private theorem mesh91to92LowPart630_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart630 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart632 : Tree := centroidTree%
  "62027 62434 62231 62333 62367 62296 a s s 62231 62239 62167 a 62224 62152 a s s a a s"
private theorem mesh91to92LowPart632_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart632 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart633 : Tree := centroidTree%
  "62027 62129 62111 62039 a s 62119 s 62007 a s 61821 61896 61751 a s 61862 61717 a 61829 61682 a s s a"
private theorem mesh91to92LowPart633_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart633 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart631 : Tree := .split .a mesh91to92LowPart632 mesh91to92LowPart633
private theorem mesh91to92LowPart631_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart631 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart632_ok,mesh91to92LowPart633_ok⟩

private def mesh91to92LowPart629 : Tree := .split .s mesh91to92LowPart630 mesh91to92LowPart631
private theorem mesh91to92LowPart629_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart629 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart630_ok,mesh91to92LowPart631_ok⟩

private def mesh91to92LowPart634 : Tree := centroidTree%
  "61614 61642 61497 a 61606 61459 a s 61621 s s 61197 61406 61441 s s 61403 s a 61197 61191 s 61109 s 60987 a a"
private theorem mesh91to92LowPart634_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart634 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart628 : Tree := .split .a mesh91to92LowPart629 mesh91to92LowPart634
private theorem mesh91to92LowPart628_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart628 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart629_ok,mesh91to92LowPart634_ok⟩

private def mesh91to92LowPart626 : Tree := .split .s mesh91to92LowPart627 mesh91to92LowPart628
private theorem mesh91to92LowPart626_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart626 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart627_ok,mesh91to92LowPart628_ok⟩

private def mesh91to92LowPart635 : Tree := centroidTree%
  "33614346 33614779 60774 60502 a s 33614748 33614460 a 33614643 33614350 a s a s 60697 33614835 a 60604 33614737 a s 60624 s 60224 a s 33613907 33614286 33613998 a s"
  "59858 s 59630 s 59527 a a"
private theorem mesh91to92LowPart635_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart635 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart625 : Tree := .split .a mesh91to92LowPart626 mesh91to92LowPart635
private theorem mesh91to92LowPart625_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart625 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart626_ok,mesh91to92LowPart635_ok⟩

private def mesh91to92LowPart643 : Tree := centroidTree%
  "62536 62611 s 62598 s 62572 s 62536 62576 s 62563 s 62536 s a 62536 62541 62505 a 62534 62499 a s s 62527 62492 a 62532 s 62525 s s"
  "62512 s a"
private theorem mesh91to92LowPart643_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart643 ⟨⟨7/16,231/512⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart644 : Tree := centroidTree%
  "62485 62477 62441 a s 62481 s 62467 s 62440 s 62424 a"
private theorem mesh91to92LowPart644_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart644 ⟨⟨231/512,119/256⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart642 : Tree := .split .a mesh91to92LowPart643 mesh91to92LowPart644
private theorem mesh91to92LowPart642_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart642 ⟨⟨7/16,119/256⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart643_ok,mesh91to92LowPart644_ok⟩

private def mesh91to92LowPart645 : Tree := centroidTree%
  "62352 62281 a 62338 62266 a s 62324 62252 a 62332 s s 62318 s 62232 a"
private theorem mesh91to92LowPart645_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart645 ⟨⟨119/256,63/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart641 : Tree := .split .a mesh91to92LowPart642 mesh91to92LowPart645
private theorem mesh91to92LowPart641_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart641 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart642_ok,mesh91to92LowPart645_ok⟩

private def mesh91to92LowPart646 : Tree := centroidTree%
  "62088 61942 a 62057 61910 a s 62026 61878 a 61995 61846 a s s 61795 61647 a 61811 s 61778 s a"
private theorem mesh91to92LowPart646_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart646 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart640 : Tree := .split .a mesh91to92LowPart641 mesh91to92LowPart646
private theorem mesh91to92LowPart640_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart640 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart641_ok,mesh91to92LowPart646_ok⟩

private def mesh91to92LowPart647 : Tree := centroidTree%
  "62531 62459 a 62518 62445 a s 62527 s 62501 s 62408 a 62262 62114 a 62233 62084 a s 62205 62055 a 62223 s s a 62013 61712 a 61952 61646"
  "a s a"
private theorem mesh91to92LowPart647_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart647 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart639 : Tree := .split .s mesh91to92LowPart640 mesh91to92LowPart647
private theorem mesh91to92LowPart639_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart639 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart640_ok,mesh91to92LowPart647_ok⟩

private def mesh91to92LowPart648 : Tree := centroidTree%
  "61549 61249 a 61478 61173 a s 61407 61096 a 61440 s s 61054 60893 s a"
private theorem mesh91to92LowPart648_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart648 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart638 : Tree := .split .a mesh91to92LowPart639 mesh91to92LowPart648
private theorem mesh91to92LowPart638_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart638 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart639_ok,mesh91to92LowPart648_ok⟩

private def mesh91to92LowPart649 : Tree := centroidTree%
  "62450 62300 a 62424 62273 a s 62398 62246 a 62417 s s 62392 s 62195 a 61891 61580 a 61830 61514 a s 61769 61448 a 6509621612 s s a 61370"
  "60733 a 61231 60573 a s a"
private theorem mesh91to92LowPart649_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart649 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart637 : Tree := .split .s mesh91to92LowPart638 mesh91to92LowPart649
private theorem mesh91to92LowPart637_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart637 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart638_ok,mesh91to92LowPart649_ok⟩

private def mesh91to92LowPart650 : Tree := centroidTree%
  "60442 33614247 a 60260 33614043 a s 6509620118 s 59429 a"
private theorem mesh91to92LowPart650_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart650 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart636 : Tree := .split .a mesh91to92LowPart637 mesh91to92LowPart650
private theorem mesh91to92LowPart636_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart636 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart637_ok,mesh91to92LowPart650_ok⟩

private def mesh91to92LowPart624 : Tree := .split .s mesh91to92LowPart625 mesh91to92LowPart636
private theorem mesh91to92LowPart624_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart624 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart625_ok,mesh91to92LowPart636_ok⟩

private def mesh91to92LowPart651 : Tree := centroidTree%
  "33615206 61614 6509622238 s 6509621901 a s 33614346 6509620578 s 6509620106 a 6509621175 s a 6509621973 6509620854 a s"
private theorem mesh91to92LowPart651_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart651 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart623 : Tree := .split .r mesh91to92LowPart624 mesh91to92LowPart651
private theorem mesh91to92LowPart623_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart623 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart624_ok,mesh91to92LowPart651_ok⟩

private def mesh91to92LowPart5 : Tree := .split .a mesh91to92LowPart6 mesh91to92LowPart623
private theorem mesh91to92LowPart5_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart6_ok,mesh91to92LowPart623_ok⟩

private def mesh91to92LowPart3 : Tree := .split .s mesh91to92LowPart4 mesh91to92LowPart5
private theorem mesh91to92LowPart3_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart4_ok,mesh91to92LowPart5_ok⟩

private def mesh91to92LowPart653 : Tree := centroidTree%
  "33609677 33611625 33612557 33613463 33613116 a s 33612557 33612558 33611995 a s a s 33611625 33612061 33610977 a s a s 33609677 33610794 33609781 a 6509615792 s 6509614673 a s a"
private theorem mesh91to92LowPart653_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart653 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart654 : Tree := centroidTree%
  "33613392 33612817 a 33613118 33612519 a s 58674 s 33612501 33611879 s a 6509617234 a 6509618458 56078 a s 6509615937 a"
private theorem mesh91to92LowPart654_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart654 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart652 : Tree := .split .s mesh91to92LowPart653 mesh91to92LowPart654
private theorem mesh91to92LowPart652_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart652 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart653_ok,mesh91to92LowPart654_ok⟩

private def mesh91to92LowPart2 : Tree := .split .a mesh91to92LowPart3 mesh91to92LowPart652
private theorem mesh91to92LowPart2_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart3_ok,mesh91to92LowPart652_ok⟩

private def mesh91to92LowPart0 : Tree := .split .s mesh91to92LowPart1 mesh91to92LowPart2
private theorem mesh91to92LowPart0_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart1_ok,mesh91to92LowPart2_ok⟩

private def mesh91to92LowPart656 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh91to92LowPart656_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart656 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart657 : Tree := centroidTree%
  "33607600 33608540 s 33607270 s 6509613530 a 33606484 33604798 s 33604794 a 33603112 33601000 a s a 6509611342 46725 a s 33603091 33601377 a 33600166 s 33599653 33597923 a 33595963 s a"
  "33596205 F a s a"
private theorem mesh91to92LowPart657_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart657 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92LowPart655 : Tree := .split .s mesh91to92LowPart656 mesh91to92LowPart657
private theorem mesh91to92LowPart655_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowPart655 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart656_ok,mesh91to92LowPart657_ok⟩

def mesh91to92LowTree : Tree := .split .a mesh91to92LowPart0 mesh91to92LowPart655
private theorem mesh91to92LowTree_ok : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92LowPart0_ok,mesh91to92LowPart655_ok⟩

theorem mesh91to92Low_accepted : Mesh.accepts markedRegister (1/32) mesh91to92Low mesh91to92LowTree mesh91to92Domain = true := mesh91to92LowTree_ok

def mesh91to92High : Band := ⟨90,91,1064/1000,4510/1000⟩

private def mesh91to92HighPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh91to92HighPart1_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh91to92HighPart4_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart7 : Tree := centroidTree%
  "62434"
private theorem mesh91to92HighPart7_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart9 : Tree := centroidTree%
  "J"
private theorem mesh91to92HighPart9_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart12 : Tree := centroidTree%
  "3"
private theorem mesh91to92HighPart12_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart14 : Tree := centroidTree%
  "3 J 6643840768 a 6643840768 r s 33611494 r 62837 7147156849 a 7147156849 r 33611494 r 6912276179 7835022790 a 7835023104 r 33611457 r s a"
private theorem mesh91to92HighPart14_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart16 : Tree := centroidTree%
  "3 F J 6593509379 a r s F 6593509493 6643841010 a r F 6610286692 6694172640 a r s s 6694172595 6761281441 s 6878721935 F 6811613018 7029716689 a r s s a 7331706538"
  "F a 8220898945 F a s a 7029717162 6509623024 a r"
private theorem mesh91to92HighPart16_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart16 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart17 : Tree := centroidTree%
  "33611419"
private theorem mesh91to92HighPart17_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart17 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart15 : Tree := .split .r mesh91to92HighPart16 mesh91to92HighPart17
private theorem mesh91to92HighPart15_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart15 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart16_ok,mesh91to92HighPart17_ok⟩

private def mesh91to92HighPart13 : Tree := .split .s mesh91to92HighPart14 mesh91to92HighPart15
private theorem mesh91to92HighPart13_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart14_ok,mesh91to92HighPart15_ok⟩

private def mesh91to92HighPart11 : Tree := .split .a mesh91to92HighPart12 mesh91to92HighPart13
private theorem mesh91to92HighPart11_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart12_ok,mesh91to92HighPart13_ok⟩

private def mesh91to92HighPart22 : Tree := centroidTree%
  "J"
private theorem mesh91to92HighPart22_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart22 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart23 : Tree := centroidTree%
  "J F J 6576732589 a r F 3 6610287020 a r s 63561 r s F J 6610286806 a r F 6593509704 6643841223 a r s 6643841127 r F 6627064122 6694172856 a"
  "r F 6660618540 6761281705 a r s 6761281605 r s a"
private theorem mesh91to92HighPart23_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart23 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart21 : Tree := .split .a mesh91to92HighPart22 mesh91to92HighPart23
private theorem mesh91to92HighPart21_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart21 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart22_ok,mesh91to92HighPart23_ok⟩

private def mesh91to92HighPart24 : Tree := centroidTree%
  "F"
private theorem mesh91to92HighPart24_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart24 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart20 : Tree := .split .r mesh91to92HighPart21 mesh91to92HighPart24
private theorem mesh91to92HighPart20_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart20 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart21_ok,mesh91to92HighPart24_ok⟩

private def mesh91to92HighPart28 : Tree := centroidTree%
  "J J F J 391509 a r s s J F J 784641 a r s F 522491 784659 a r F 522507 6661339425 a r s s a"
private theorem mesh91to92HighPart28_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart28 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart29 : Tree := centroidTree%
  "F 6594623847 6643841439 a r F 6628178298 6710950289 a r s F 6678509966 6778059140 a r F 6762396066 F a r s s F 6727727389 6878722201 a r F 6828390671 F a"
  "r s F F F a r F s s a"
private theorem mesh91to92HighPart29_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart29 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart27 : Tree := .split .a mesh91to92HighPart28 mesh91to92HighPart29
private theorem mesh91to92HighPart27_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart27 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart28_ok,mesh91to92HighPart29_ok⟩

private def mesh91to92HighPart30 : Tree := centroidTree%
  "6660618275 7600142371 a"
private theorem mesh91to92HighPart30_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart30 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart26 : Tree := .split .r mesh91to92HighPart27 mesh91to92HighPart30
private theorem mesh91to92HighPart26_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart26 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart27_ok,mesh91to92HighPart30_ok⟩

private def mesh91to92HighPart31 : Tree := centroidTree%
  "F"
private theorem mesh91to92HighPart31_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart31 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart25 : Tree := .split .r mesh91to92HighPart26 mesh91to92HighPart31
private theorem mesh91to92HighPart25_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart25 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart26_ok,mesh91to92HighPart31_ok⟩

private def mesh91to92HighPart19 : Tree := .split .s mesh91to92HighPart20 mesh91to92HighPart25
private theorem mesh91to92HighPart19_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart19 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart20_ok,mesh91to92HighPart25_ok⟩

private def mesh91to92HighPart35 : Tree := centroidTree%
  "F 6660618324 6761281487 a r F 6727727172 6861944765 a r s F 6811613235 7029716908 a r F 6945830947 F a r s s F 6945830727 F a r F F F a"
  "r s F s a 6509623399 r"
private theorem mesh91to92HighPart35_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart35 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart36 : Tree := centroidTree%
  "F 6509622944 r F 6509622903 r s"
private theorem mesh91to92HighPart36_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart36 ⟨⟨49/128,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart34 : Tree := .split .a mesh91to92HighPart35 mesh91to92HighPart36
private theorem mesh91to92HighPart34_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart34 ⟨⟨21/64,7/16⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart35_ok,mesh91to92HighPart36_ok⟩

private def mesh91to92HighPart37 : Tree := centroidTree%
  "33611343"
private theorem mesh91to92HighPart37_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart37 ⟨⟨21/64,7/16⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart33 : Tree := .split .r mesh91to92HighPart34 mesh91to92HighPart37
private theorem mesh91to92HighPart33_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart33 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart34_ok,mesh91to92HighPart37_ok⟩

private def mesh91to92HighPart38 : Tree := centroidTree%
  "F F a F s F a 6509623331 6509623297 6509623036 a s 6509622863 6509622748 6509622450 a s a r 56836 r"
private theorem mesh91to92HighPart38_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart38 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart32 : Tree := .split .s mesh91to92HighPart33 mesh91to92HighPart38
private theorem mesh91to92HighPart32_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart32 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart33_ok,mesh91to92HighPart38_ok⟩

private def mesh91to92HighPart18 : Tree := .split .a mesh91to92HighPart19 mesh91to92HighPart32
private theorem mesh91to92HighPart18_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart18 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart19_ok,mesh91to92HighPart32_ok⟩

private def mesh91to92HighPart10 : Tree := .split .s mesh91to92HighPart11 mesh91to92HighPart18
private theorem mesh91to92HighPart10_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart11_ok,mesh91to92HighPart18_ok⟩

private def mesh91to92HighPart8 : Tree := .split .a mesh91to92HighPart9 mesh91to92HighPart10
private theorem mesh91to92HighPart8_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart9_ok,mesh91to92HighPart10_ok⟩

private def mesh91to92HighPart6 : Tree := .split .s mesh91to92HighPart7 mesh91to92HighPart8
private theorem mesh91to92HighPart6_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart7_ok,mesh91to92HighPart8_ok⟩

private def mesh91to92HighPart40 : Tree := centroidTree%
  "33615206 61614 62027 62434 F a 6509622238 r s F 6509621831 r F 6509622086 r s a 33611569 r s 6509621418 6509621178 a 33611645 r 6509621591 6509621018 a 33611569 r s a"
  "s 6509620578 6509620106 a 6509620815 6509619669 a s a"
private theorem mesh91to92HighPart40_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart40 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart43 : Tree := centroidTree%
  "F F a F s 6509622579 r F 6509622027 r F 6509621968 r s a F 6509622480 r F 6509622431 r s F 6509621909 r 6509621849 s a s 33611494 r 6509621452"
  "6509620858 a 33611494 r 6509621313 60893 a 33611419 r s a"
private theorem mesh91to92HighPart43_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart43 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart44 : Tree := centroidTree%
  "F 6509622381 6509622283 6509622145 6509621832 a s s 6509621790 6509621672 s a 6509621372 6509621239 s a r 6509616715 F 33597982 F 33597883 F s a s a r r"
private theorem mesh91to92HighPart44_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart44 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart42 : Tree := .split .s mesh91to92HighPart43 mesh91to92HighPart44
private theorem mesh91to92HighPart42_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart42 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart43_ok,mesh91to92HighPart44_ok⟩

private def mesh91to92HighPart46 : Tree := centroidTree%
  "6509620854"
private theorem mesh91to92HighPart46_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart46 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart48 : Tree := centroidTree%
  "6509620118 F s F a"
private theorem mesh91to92HighPart48_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart48 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart50 : Tree := centroidTree%
  "33611343"
private theorem mesh91to92HighPart50_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart50 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart52 : Tree := centroidTree%
  "56836"
private theorem mesh91to92HighPart52_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart52 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart54 : Tree := centroidTree%
  "6509616602"
private theorem mesh91to92HighPart54_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart54 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart56 : Tree := centroidTree%
  "33597834"
private theorem mesh91to92HighPart56_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart56 ⟨⟨21/32,7/8⟩,⟨3/4,7/8⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart57 : Tree := centroidTree%
  "F 33586232 F s 33586232 33586198 F s 33586198 F s a s a 33586232 33586198 33586181 F r s 33586198 33586181 F r s a s 33586232 33586198 33586181 F r"
  "s 33586198 33586181 F r s a s a a a"
private theorem mesh91to92HighPart57_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart57 ⟨⟨21/32,7/8⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart55 : Tree := .split .r mesh91to92HighPart56 mesh91to92HighPart57
private theorem mesh91to92HighPart55_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart55 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart56_ok,mesh91to92HighPart57_ok⟩

private def mesh91to92HighPart53 : Tree := .split .r mesh91to92HighPart54 mesh91to92HighPart55
private theorem mesh91to92HighPart53_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart53 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart54_ok,mesh91to92HighPart55_ok⟩

private def mesh91to92HighPart51 : Tree := .split .s mesh91to92HighPart52 mesh91to92HighPart53
private theorem mesh91to92HighPart51_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart51 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart52_ok,mesh91to92HighPart53_ok⟩

private def mesh91to92HighPart49 : Tree := .split .s mesh91to92HighPart50 mesh91to92HighPart51
private theorem mesh91to92HighPart49_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart49 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart50_ok,mesh91to92HighPart51_ok⟩

private def mesh91to92HighPart47 : Tree := .split .r mesh91to92HighPart48 mesh91to92HighPart49
private theorem mesh91to92HighPart47_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart47 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart48_ok,mesh91to92HighPart49_ok⟩

private def mesh91to92HighPart45 : Tree := .split .s mesh91to92HighPart46 mesh91to92HighPart47
private theorem mesh91to92HighPart45_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart45 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart46_ok,mesh91to92HighPart47_ok⟩

private def mesh91to92HighPart41 : Tree := .split .a mesh91to92HighPart42 mesh91to92HighPart45
private theorem mesh91to92HighPart41_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart41 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart42_ok,mesh91to92HighPart45_ok⟩

private def mesh91to92HighPart39 : Tree := .split .s mesh91to92HighPart40 mesh91to92HighPart41
private theorem mesh91to92HighPart39_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart39 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart40_ok,mesh91to92HighPart41_ok⟩

private def mesh91to92HighPart5 : Tree := .split .a mesh91to92HighPart6 mesh91to92HighPart39
private theorem mesh91to92HighPart5_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart6_ok,mesh91to92HighPart39_ok⟩

private def mesh91to92HighPart3 : Tree := .split .s mesh91to92HighPart4 mesh91to92HighPart5
private theorem mesh91to92HighPart3_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart4_ok,mesh91to92HighPart5_ok⟩

private def mesh91to92HighPart59 : Tree := centroidTree%
  "33609677 6509618835 6509618586 a s 6509618835 a"
private theorem mesh91to92HighPart59_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart59 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart62 : Tree := centroidTree%
  "6509620154"
private theorem mesh91to92HighPart62_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart62 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart64 : Tree := centroidTree%
  "6509619289"
private theorem mesh91to92HighPart64_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart64 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart66 : Tree := centroidTree%
  "6509618856"
private theorem mesh91to92HighPart66_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart66 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart68 : Tree := centroidTree%
  "F"
private theorem mesh91to92HighPart68_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart68 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart71 : Tree := centroidTree%
  "6509616640"
private theorem mesh91to92HighPart71_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart71 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart73 : Tree := centroidTree%
  "6509616602 F a"
private theorem mesh91to92HighPart73_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart73 ⟨⟨7/8,35/32⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart75 : Tree := centroidTree%
  "33597834"
private theorem mesh91to92HighPart75_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart75 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart78 : Tree := centroidTree%
  "33586232 33586198 33586181 C r s 33586198 33586181 C r s a s 33586232 33586198 33586181 C r s 33586198 33586181 C r s a s a"
private theorem mesh91to92HighPart78_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart78 ⟨⟨7/8,119/128⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart79 : Tree := centroidTree%
  "33586232 33586198 33586181 C r s 33586198 33586181 C r s a s 33586232 33586198 33586181 C r s 33586198 33586181 C r s a s a"
private theorem mesh91to92HighPart79_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart79 ⟨⟨119/128,63/64⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart77 : Tree := .split .a mesh91to92HighPart78 mesh91to92HighPart79
private theorem mesh91to92HighPart77_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart77 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart78_ok,mesh91to92HighPart79_ok⟩

private def mesh91to92HighPart81 : Tree := centroidTree%
  "33586232 33586198 33586181 C r s 33586198 33586181 C r s a s 33586232 33586198 F C r s 33586198 F C r s a s a"
private theorem mesh91to92HighPart81_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart81 ⟨⟨63/64,133/128⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart82 : Tree := centroidTree%
  "33586232 33586198 F C r s 33586198 F C r s a s 33586232 33586198 F C r s 33586198 F s a s a"
private theorem mesh91to92HighPart82_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart82 ⟨⟨133/128,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart80 : Tree := .split .a mesh91to92HighPart81 mesh91to92HighPart82
private theorem mesh91to92HighPart80_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart80 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart81_ok,mesh91to92HighPart82_ok⟩

private def mesh91to92HighPart76 : Tree := .split .a mesh91to92HighPart77 mesh91to92HighPart80
private theorem mesh91to92HighPart76_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart76 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart77_ok,mesh91to92HighPart80_ok⟩

private def mesh91to92HighPart74 : Tree := .split .r mesh91to92HighPart75 mesh91to92HighPart76
private theorem mesh91to92HighPart74_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart74 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart75_ok,mesh91to92HighPart76_ok⟩

private def mesh91to92HighPart72 : Tree := .split .r mesh91to92HighPart73 mesh91to92HighPart74
private theorem mesh91to92HighPart72_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart72 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart73_ok,mesh91to92HighPart74_ok⟩

private def mesh91to92HighPart70 : Tree := .split .s mesh91to92HighPart71 mesh91to92HighPart72
private theorem mesh91to92HighPart70_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart70 ⟨⟨7/8,35/32⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart71_ok,mesh91to92HighPart72_ok⟩

private def mesh91to92HighPart83 : Tree := centroidTree%
  "6509614196 F 33597834 F 33586198 F s F a r F a s r F 33597834 F s F a r a s 33606902 F s F a a"
private theorem mesh91to92HighPart83_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart83 ⟨⟨35/32,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart69 : Tree := .split .a mesh91to92HighPart70 mesh91to92HighPart83
private theorem mesh91to92HighPart69_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart69 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart70_ok,mesh91to92HighPart83_ok⟩

private def mesh91to92HighPart67 : Tree := .split .r mesh91to92HighPart68 mesh91to92HighPart69
private theorem mesh91to92HighPart67_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart67 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart68_ok,mesh91to92HighPart69_ok⟩

private def mesh91to92HighPart65 : Tree := .split .s mesh91to92HighPart66 mesh91to92HighPart67
private theorem mesh91to92HighPart65_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart65 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart66_ok,mesh91to92HighPart67_ok⟩

private def mesh91to92HighPart63 : Tree := .split .s mesh91to92HighPart64 mesh91to92HighPart65
private theorem mesh91to92HighPart63_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart63 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart64_ok,mesh91to92HighPart65_ok⟩

private def mesh91to92HighPart61 : Tree := .split .s mesh91to92HighPart62 mesh91to92HighPart63
private theorem mesh91to92HighPart61_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart61 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart62_ok,mesh91to92HighPart63_ok⟩

private def mesh91to92HighPart84 : Tree := centroidTree%
  "6509615937 33607814 33606205 F s F a s 33605033 F s a s"
private theorem mesh91to92HighPart84_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart84 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart60 : Tree := .split .a mesh91to92HighPart61 mesh91to92HighPart84
private theorem mesh91to92HighPart60_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart60 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart61_ok,mesh91to92HighPart84_ok⟩

private def mesh91to92HighPart58 : Tree := .split .s mesh91to92HighPart59 mesh91to92HighPart60
private theorem mesh91to92HighPart58_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart58 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart59_ok,mesh91to92HighPart60_ok⟩

private def mesh91to92HighPart2 : Tree := .split .a mesh91to92HighPart3 mesh91to92HighPart58
private theorem mesh91to92HighPart2_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart3_ok,mesh91to92HighPart58_ok⟩

private def mesh91to92HighPart0 : Tree := .split .s mesh91to92HighPart1 mesh91to92HighPart2
private theorem mesh91to92HighPart0_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart1_ok,mesh91to92HighPart2_ok⟩

private def mesh91to92HighPart86 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh91to92HighPart86_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart86 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart87 : Tree := centroidTree%
  "6509616009 33606484 33604798 s 33604794 a 33603112 33601000 a s a 6509611342 F F a s 33601157 F s a s 33603091 33601377 a 33600166 s 33599653 33597923 a 33595963 s a"
  "F F a s a"
private theorem mesh91to92HighPart87_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart87 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh91to92HighPart85 : Tree := .split .s mesh91to92HighPart86 mesh91to92HighPart87
private theorem mesh91to92HighPart85_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighPart85 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart86_ok,mesh91to92HighPart87_ok⟩

def mesh91to92HighTree : Tree := .split .a mesh91to92HighPart0 mesh91to92HighPart85
private theorem mesh91to92HighTree_ok : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh91to92HighPart0_ok,mesh91to92HighPart85_ok⟩

theorem mesh91to92High_accepted : Mesh.accepts markedRegister (1) mesh91to92High mesh91to92HighTree mesh91to92Domain = true := mesh91to92HighTree_ok

theorem mesh91to92_bound {n : ℕ} (hn : 91 ≤ n) (hN : n ≤ 92) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨91,92,52,7/2,2222/1000⟩
  apply degreeBound_of_atlasWith (Mesh.accepts markedRegister) (Mesh.normalized marked_supports) e
    (.split 5 mesh91to92High mesh91to92HighTree (.low mesh91to92Low mesh91to92LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,mesh91to92High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^5 = 1/32 by norm_num]
  exact mesh91to92Low_accepted

end Borcea.FiniteExclusions.SharpLog
