import Borcea.SeventeenMeshPhysical
import Borcea.SeventeenFineOffsets

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover FiniteCells

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def mesh90to90Domain : Cell := ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

def mesh90to90Low : Band := ⟨89,89,2189/1000,4499/1000⟩

private def mesh90to90LowPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh90to90LowPart1_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh90to90LowPart4_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart7 : Tree := centroidTree%
  "62434"
private theorem mesh90to90LowPart7_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart9 : Tree := centroidTree%
  "J"
private theorem mesh90to90LowPart9_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart12 : Tree := centroidTree%
  "J"
private theorem mesh90to90LowPart12_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart15 : Tree := centroidTree%
  "J J 63037 6627063552 s s a"
private theorem mesh90to90LowPart15_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart15 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart18 : Tree := centroidTree%
  "62636 6677394801 s"
private theorem mesh90to90LowPart18_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart18 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart20 : Tree := centroidTree%
  "62636 62536 62636 62636 62586 62611 62631 62614 a s 62611 62631 62614 a s r s 33616401 r a a s a"
private theorem mesh90to90LowPart20_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart20 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart22 : Tree := centroidTree%
  "62737 6761280781 a 6727726449 6778058047 6778058050 6794835231 6794835223 62729 a 6794835223 62729 a r s a s 33616078 r a s"
private theorem mesh90to90LowPart22_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart22 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart26 : Tree := centroidTree%
  "62687 6794835188 6794835205 s 6794835188 6794835205 s r s 33616240 r"
private theorem mesh90to90LowPart26_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart26 ⟨⟨217/512,875/2048⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart27 : Tree := centroidTree%
  "62687 3 62689 62681 a 62690 s r 62689 s 62689 62681 a 62690 s 6811612384 r 62689 s r s 33616240 r 62662 3 62674 62676 s r s 62662 62674"
  "62676 s 6811612370 r s r 62674 s 33616240 r a"
private theorem mesh90to90LowPart27_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart27 ⟨⟨875/2048,441/1024⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart25 : Tree := .split .a mesh90to90LowPart26 mesh90to90LowPart27
private theorem mesh90to90LowPart25_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart25 ⟨⟨217/512,441/1024⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart26_ok,mesh90to90LowPart27_ok⟩

private def mesh90to90LowPart29 : Tree := centroidTree%
  "62662 62646 a 62660 62642 a s 62662 62646 a 62660 62642 a s r 62657 62639 a 62654 62636 a s 62657 62639 a 62654 62636 a s r s 33616240"
  "r"
private theorem mesh90to90LowPart29_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart29 ⟨⟨441/1024,889/2048⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart30 : Tree := centroidTree%
  "62628 62610 a 62625 62607 a s 62628 62610 a 62625 62607 a s r 62622 62604 a 62624 s 62622 62604 a 62624 s r s 33616240 r"
private theorem mesh90to90LowPart30_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart30 ⟨⟨889/2048,7/16⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart28 : Tree := .split .a mesh90to90LowPart29 mesh90to90LowPart30
private theorem mesh90to90LowPart28_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart28 ⟨⟨441/1024,7/16⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart29_ok,mesh90to90LowPart30_ok⟩

private def mesh90to90LowPart24 : Tree := .split .a mesh90to90LowPart25 mesh90to90LowPart28
private theorem mesh90to90LowPart24_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart24 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨113/128,227/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart25_ok,mesh90to90LowPart28_ok⟩

private def mesh90to90LowPart33 : Tree := centroidTree%
  "6794835197 62703 a 6794835194 62700 a s 6794835197 62703 a 6794835194 62700 a s r 33616078 r 62715 62697 a 62712 62694 a s 62715 62697 a 62712 62694 a s r"
  "33615997 r s"
private theorem mesh90to90LowPart33_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart33 ⟨⟨217/512,875/2048⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart34 : Tree := centroidTree%
  "62686 62668 a 62683 62665 a s 62686 62668 a 62683 62665 a s r 62679 62662 a 62676 62659 a s 62679 62662 a 62676 62659 a s r s 33616078"
  "r"
private theorem mesh90to90LowPart34_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart34 ⟨⟨875/2048,441/1024⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart32 : Tree := .split .a mesh90to90LowPart33 mesh90to90LowPart34
private theorem mesh90to90LowPart32_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart32 ⟨⟨217/512,441/1024⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart33_ok,mesh90to90LowPart34_ok⟩

private def mesh90to90LowPart35 : Tree := centroidTree%
  "62651 62633 a 62647 62630 a s 62651 62633 a 62647 62630 a s r 62649 s 33616078 r 62621 a"
private theorem mesh90to90LowPart35_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart35 ⟨⟨441/1024,7/16⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart31 : Tree := .split .a mesh90to90LowPart32 mesh90to90LowPart35
private theorem mesh90to90LowPart31_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart31 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨227/256,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart32_ok,mesh90to90LowPart35_ok⟩

private def mesh90to90LowPart23 : Tree := .split .s mesh90to90LowPart24 mesh90to90LowPart31
private theorem mesh90to90LowPart23_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart23 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart24_ok,mesh90to90LowPart31_ok⟩

private def mesh90to90LowPart21 : Tree := .split .a mesh90to90LowPart22 mesh90to90LowPart23
private theorem mesh90to90LowPart21_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart21 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart22_ok,mesh90to90LowPart23_ok⟩

private def mesh90to90LowPart19 : Tree := .split .s mesh90to90LowPart20 mesh90to90LowPart21
private theorem mesh90to90LowPart19_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart19 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart20_ok,mesh90to90LowPart21_ok⟩

private def mesh90to90LowPart17 : Tree := .split .a mesh90to90LowPart18 mesh90to90LowPart19
private theorem mesh90to90LowPart17_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart17 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart18_ok,mesh90to90LowPart19_ok⟩

private def mesh90to90LowPart38 : Tree := centroidTree%
  "6643840569 6710949530 s"
private theorem mesh90to90LowPart38_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart38 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart40 : Tree := centroidTree%
  "6710949333 6694172170 6744503749 a s"
private theorem mesh90to90LowPart40_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart40 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart41 : Tree := centroidTree%
  "6727726591 6761281012 s 6761280954 6761280938 6794835335 a 33615509 r s 6778058148 6794835359 6778058135 62857 a s 6794835359 6778058135 62857 a s r s 6794835324 62845 s 6794835324 62845 s r 62842 s"
  "62831 a a 33615428 r s a"
private theorem mesh90to90LowPart41_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart41 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart39 : Tree := .split .s mesh90to90LowPart40 mesh90to90LowPart41
private theorem mesh90to90LowPart39_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart39 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart40_ok,mesh90to90LowPart41_ok⟩

private def mesh90to90LowPart37 : Tree := .split .a mesh90to90LowPart38 mesh90to90LowPart39
private theorem mesh90to90LowPart37_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart37 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart38_ok,mesh90to90LowPart39_ok⟩

private def mesh90to90LowPart46 : Tree := centroidTree%
  "6744503692 6744503676 6778058073 a s 33615916 r"
private theorem mesh90to90LowPart46_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart46 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart47 : Tree := centroidTree%
  "6794835260 6778058033 62755 a 6794835246 62752 a s 6778058033 62755 a 6794835246 62752 a s r s 3 6794835220 62742 s r 62741 s 6794835220 62742 s 6811612436 r 62741 s r"
  "62737 s 62726 a a 33615916 r"
private theorem mesh90to90LowPart47_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart47 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart45 : Tree := .split .a mesh90to90LowPart46 mesh90to90LowPart47
private theorem mesh90to90LowPart45_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart45 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨57/64,229/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart46_ok,mesh90to90LowPart47_ok⟩

private def mesh90to90LowPart49 : Tree := centroidTree%
  "6761280886 6794835283 a 33615754 r 6794835312 6794835272 62778 a 6794835272 62778 a r 62793 62775 a 62793 62775 a r s a 33615673 r s"
private theorem mesh90to90LowPart49_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart49 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart51 : Tree := centroidTree%
  "62767 62749 a 62764 62746 a s 62767 62749 a 62764 62746 a s r 62761 62743 a 62757 62740 a s 62761 62743 a 62757 62740 a s r s 33615754"
  "r"
private theorem mesh90to90LowPart51_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart51 ⟨⟨427/1024,861/2048⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart52 : Tree := centroidTree%
  "62731 62714 a 62728 62711 a s 62731 62714 a 62728 62711 a s r 62725 62708 a 62727 s 62725 62708 a 62727 s r s 33615754 r"
private theorem mesh90to90LowPart52_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart52 ⟨⟨861/2048,217/512⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart50 : Tree := .split .a mesh90to90LowPart51 mesh90to90LowPart52
private theorem mesh90to90LowPart50_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart50 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart51_ok,mesh90to90LowPart52_ok⟩

private def mesh90to90LowPart48 : Tree := .split .a mesh90to90LowPart49 mesh90to90LowPart50
private theorem mesh90to90LowPart48_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart48 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨229/256,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart49_ok,mesh90to90LowPart50_ok⟩

private def mesh90to90LowPart44 : Tree := .split .s mesh90to90LowPart45 mesh90to90LowPart48
private theorem mesh90to90LowPart44_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart44 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart45_ok,mesh90to90LowPart48_ok⟩

private def mesh90to90LowPart55 : Tree := centroidTree%
  "62708 62691 a 62705 62688 a s 62708 62691 a 62705 62688 a s r 62702 62685 a 62699 62681 a s 62702 62685 a 62699 62681 a s r s 33615916"
  "r 62701 s"
private theorem mesh90to90LowPart55_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart55 ⟨⟨217/512,875/2048⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart56 : Tree := centroidTree%
  "62673 62656 a 62675 s 62673 62656 a 62675 s r 62672 s 33615916 r 62666 s"
private theorem mesh90to90LowPart56_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart56 ⟨⟨875/2048,441/1024⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart54 : Tree := .split .a mesh90to90LowPart55 mesh90to90LowPart56
private theorem mesh90to90LowPart54_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart54 ⟨⟨217/512,441/1024⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart55_ok,mesh90to90LowPart56_ok⟩

private def mesh90to90LowPart57 : Tree := centroidTree%
  "62643 62608 a 62637 62601 a s 33615916 r 62630 62595 a 62624 62588 a s 33615754 r s"
private theorem mesh90to90LowPart57_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart57 ⟨⟨441/1024,7/16⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart53 : Tree := .split .a mesh90to90LowPart54 mesh90to90LowPart57
private theorem mesh90to90LowPart53_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart53 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart54_ok,mesh90to90LowPart57_ok⟩

private def mesh90to90LowPart43 : Tree := .split .a mesh90to90LowPart44 mesh90to90LowPart53
private theorem mesh90to90LowPart43_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart43 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨57/64,115/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart44_ok,mesh90to90LowPart53_ok⟩

private def mesh90to90LowPart62 : Tree := centroidTree%
  "6794835306 6794835298 62804 a s 6794835306 6794835298 62804 a s r 33615591 r 62819 62801 a 62816 62798 a s 62819 62801 a 62816 62798 a s r 33615509 r s"
private theorem mesh90to90LowPart62_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart62 ⟨⟨105/256,847/2048⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart63 : Tree := centroidTree%
  "62790 62772 a 62787 62769 a s 62790 62772 a 62787 62769 a s r 62784 62766 a 62781 62763 a s 62784 62766 a 62781 62763 a s r s 33615591"
  "r"
private theorem mesh90to90LowPart63_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart63 ⟨⟨847/2048,427/1024⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart61 : Tree := .split .a mesh90to90LowPart62 mesh90to90LowPart63
private theorem mesh90to90LowPart61_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart61 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart62_ok,mesh90to90LowPart63_ok⟩

private def mesh90to90LowPart64 : Tree := centroidTree%
  "62754 62737 a 62751 62734 a s 62754 62737 a 62751 62734 a s r 62754 s 33615591 r 62724 a"
private theorem mesh90to90LowPart64_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart64 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart60 : Tree := .split .a mesh90to90LowPart61 mesh90to90LowPart64
private theorem mesh90to90LowPart60_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart60 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨115/128,231/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart61_ok,mesh90to90LowPart64_ok⟩

private def mesh90to90LowPart67 : Tree := centroidTree%
  "62813 62795 a 62810 62792 a s 62813 62795 a 62810 62792 a s r 62807 62789 a 62804 62786 a s 62807 62789 a 62804 62786 a s r s 33615428"
  "r"
private theorem mesh90to90LowPart67_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart67 ⟨⟨105/256,847/2048⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart68 : Tree := centroidTree%
  "62778 62760 a 62780 s 62778 62760 a 62780 s r 62777 s 33615428 r"
private theorem mesh90to90LowPart68_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart68 ⟨⟨847/2048,427/1024⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart66 : Tree := .split .a mesh90to90LowPart67 mesh90to90LowPart68
private theorem mesh90to90LowPart66_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart66 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart67_ok,mesh90to90LowPart68_ok⟩

private def mesh90to90LowPart69 : Tree := centroidTree%
  "62748 62712 a 62741 62706 a s 33615428 r"
private theorem mesh90to90LowPart69_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart69 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart65 : Tree := .split .a mesh90to90LowPart66 mesh90to90LowPart69
private theorem mesh90to90LowPart65_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart65 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨231/256,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart66_ok,mesh90to90LowPart69_ok⟩

private def mesh90to90LowPart59 : Tree := .split .s mesh90to90LowPart60 mesh90to90LowPart65
private theorem mesh90to90LowPart59_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart59 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart60_ok,mesh90to90LowPart65_ok⟩

private def mesh90to90LowPart70 : Tree := centroidTree%
  "62689 62653 a 62683 62647 a s 33615591 r 62676 62641 a 62670 62635 a s 33615428 r s 62618 62582 a 62622 s 33615591 r 62616 s a"
private theorem mesh90to90LowPart70_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart70 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart58 : Tree := .split .a mesh90to90LowPart59 mesh90to90LowPart70
private theorem mesh90to90LowPart58_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart58 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨115/128,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart59_ok,mesh90to90LowPart70_ok⟩

private def mesh90to90LowPart42 : Tree := .split .s mesh90to90LowPart43 mesh90to90LowPart58
private theorem mesh90to90LowPart42_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart42 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart43_ok,mesh90to90LowPart58_ok⟩

private def mesh90to90LowPart36 : Tree := .split .a mesh90to90LowPart37 mesh90to90LowPart42
private theorem mesh90to90LowPart36_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart36 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart37_ok,mesh90to90LowPart42_ok⟩

private def mesh90to90LowPart16 : Tree := .split .s mesh90to90LowPart17 mesh90to90LowPart36
private theorem mesh90to90LowPart16_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart16 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart17_ok,mesh90to90LowPart36_ok⟩

private def mesh90to90LowPart14 : Tree := .split .a mesh90to90LowPart15 mesh90to90LowPart16
private theorem mesh90to90LowPart14_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart15_ok,mesh90to90LowPart16_ok⟩

private def mesh90to90LowPart73 : Tree := centroidTree%
  "J 6593509514 s 6643840914 6660617997 6694172409 6677395165 6727726744 a s s a a"
private theorem mesh90to90LowPart73_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart73 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart75 : Tree := centroidTree%
  "3 6627063794 a 6610286692 6660618208 a s"
private theorem mesh90to90LowPart75_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart75 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart78 : Tree := centroidTree%
  "6694172525"
private theorem mesh90to90LowPart78_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart78 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart79 : Tree := centroidTree%
  "6744504019 6761281166 6744503935 6778058333 a s 33614604 r 6761281146 6794835573 s 33614438 r 6794835543 6794835541 s 6794835543 6794835541 s r 33614438 r 63057 63040 a 63055 63037 a s 63057 63040 a"
  "63055 63037 a s r 33614355 r s a s a"
private theorem mesh90to90LowPart79_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart79 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart77 : Tree := .split .a mesh90to90LowPart78 mesh90to90LowPart79
private theorem mesh90to90LowPart77_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart77 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart78_ok,mesh90to90LowPart79_ok⟩

private def mesh90to90LowPart81 : Tree := centroidTree%
  "6710949704 6727726852 6744504058 6744504044 6778058442 a s 33614105 r s a"
private theorem mesh90to90LowPart81_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart81 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart84 : Tree := centroidTree%
  "6761281206 6778058387 6778058382 6794835595 s 6778058382 6794835595 s r s 33614272 r a"
private theorem mesh90to90LowPart84_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart84 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart86 : Tree := centroidTree%
  "6778058347 63070 a 63085 63067 a s 6778058347 63070 a 63085 63067 a s r 33614272 r 63082 63065 a 63080 63062 a s 63082 63065 a 63080 63062 a s r"
  "33614189 r s"
private theorem mesh90to90LowPart86_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart86 ⟨⟨385/1024,777/2048⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart87 : Tree := centroidTree%
  "63052 63035 a 63050 63032 a s 63052 63035 a 63050 63032 a s r 63047 63029 a 63044 63027 a s 63047 63029 a 63044 63027 a s r s 33614272"
  "r"
private theorem mesh90to90LowPart87_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart87 ⟨⟨777/2048,49/128⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart85 : Tree := .split .a mesh90to90LowPart86 mesh90to90LowPart87
private theorem mesh90to90LowPart85_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart85 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart86_ok,mesh90to90LowPart87_ok⟩

private def mesh90to90LowPart83 : Tree := .split .a mesh90to90LowPart84 mesh90to90LowPart85
private theorem mesh90to90LowPart83_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart83 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨119/128,239/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart84_ok,mesh90to90LowPart85_ok⟩

private def mesh90to90LowPart89 : Tree := centroidTree%
  "6794835623 6794835606 63125 6794835601 63122 s r s a 63112 6794835588 63110 s r 63107 s 63095 a a 33614105 r"
private theorem mesh90to90LowPart89_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart89 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart91 : Tree := centroidTree%
  "63077 63059 a 63074 63057 a s 63077 63059 a 63074 63057 a s r 63072 63054 a 63069 63052 a s 63072 63054 a 63069 63052 a s r s 33614105"
  "r"
private theorem mesh90to90LowPart91_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart91 ⟨⟨385/1024,777/2048⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart92 : Tree := centroidTree%
  "63042 63024 a 63044 s 63042 63024 a 63044 s r 63041 s 33614105 r"
private theorem mesh90to90LowPart92_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart92 ⟨⟨777/2048,49/128⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart90 : Tree := .split .a mesh90to90LowPart91 mesh90to90LowPart92
private theorem mesh90to90LowPart90_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart90 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart91_ok,mesh90to90LowPart92_ok⟩

private def mesh90to90LowPart88 : Tree := .split .a mesh90to90LowPart89 mesh90to90LowPart90
private theorem mesh90to90LowPart88_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart88 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨239/256,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart89_ok,mesh90to90LowPart90_ok⟩

private def mesh90to90LowPart82 : Tree := .split .s mesh90to90LowPart83 mesh90to90LowPart88
private theorem mesh90to90LowPart82_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart82 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart83_ok,mesh90to90LowPart88_ok⟩

private def mesh90to90LowPart80 : Tree := .split .a mesh90to90LowPart81 mesh90to90LowPart82
private theorem mesh90to90LowPart80_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart80 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart81_ok,mesh90to90LowPart82_ok⟩

private def mesh90to90LowPart76 : Tree := .split .s mesh90to90LowPart77 mesh90to90LowPart80
private theorem mesh90to90LowPart76_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart76 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart77_ok,mesh90to90LowPart80_ok⟩

private def mesh90to90LowPart74 : Tree := .split .a mesh90to90LowPart75 mesh90to90LowPart76
private theorem mesh90to90LowPart74_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart74 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart75_ok,mesh90to90LowPart76_ok⟩

private def mesh90to90LowPart72 : Tree := .split .s mesh90to90LowPart73 mesh90to90LowPart74
private theorem mesh90to90LowPart72_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart72 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart73_ok,mesh90to90LowPart74_ok⟩

private def mesh90to90LowPart97 : Tree := centroidTree%
  "6710949491 6744503854 6761281059 6744503828 6778058225 a s 33615100 r s a"
private theorem mesh90to90LowPart97_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart97 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart100 : Tree := centroidTree%
  "6761280991 6794835388 a 6778058201 6794835382 62898 62881 a s 6794835382 62898 62881 a s r a s 33615264 r"
private theorem mesh90to90LowPart100_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart100 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart102 : Tree := centroidTree%
  "62872 62854 a 62869 62851 a s 62872 62854 a 62869 62851 a s r 62866 62848 a 62863 62845 a s 62866 62848 a 62863 62845 a s r s 33615264"
  "r"
private theorem mesh90to90LowPart102_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart102 ⟨⟨413/1024,833/2048⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart103 : Tree := centroidTree%
  "62837 62819 a 62834 62816 a s 62837 62819 a 62834 62816 a s r 62831 62813 a 62833 s 62831 62813 a 62833 s r s 33615264 r"
private theorem mesh90to90LowPart103_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart103 ⟨⟨833/2048,105/256⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart101 : Tree := .split .a mesh90to90LowPart102 mesh90to90LowPart103
private theorem mesh90to90LowPart101_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart101 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart102_ok,mesh90to90LowPart103_ok⟩

private def mesh90to90LowPart99 : Tree := .split .a mesh90to90LowPart100 mesh90to90LowPart101
private theorem mesh90to90LowPart99_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart99 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨29/32,233/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart100_ok,mesh90to90LowPart101_ok⟩

private def mesh90to90LowPart106 : Tree := centroidTree%
  "6794835412 6794835409 s 6794835412 6794835409 s r 33615100 r 62925 62907 a 62922 62905 a s 62925 62907 a 62922 62905 a s r 33615018 r s"
private theorem mesh90to90LowPart106_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart106 ⟨⟨203/512,819/2048⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart107 : Tree := centroidTree%
  "62896 62878 a 62893 62875 a s 62896 62878 a 62893 62875 a s r 62890 62872 a 62887 62869 a s 62890 62872 a 62887 62869 a s r s 33615100"
  "r"
private theorem mesh90to90LowPart107_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart107 ⟨⟨819/2048,413/1024⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart105 : Tree := .split .a mesh90to90LowPart106 mesh90to90LowPart107
private theorem mesh90to90LowPart105_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart105 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart106_ok,mesh90to90LowPart107_ok⟩

private def mesh90to90LowPart108 : Tree := centroidTree%
  "62860 62843 a 62857 62840 a s 62860 62843 a 62857 62840 a s r 62860 s 33615100 r 62830 a"
private theorem mesh90to90LowPart108_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart108 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart104 : Tree := .split .a mesh90to90LowPart105 mesh90to90LowPart108
private theorem mesh90to90LowPart104_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart104 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨233/256,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart105_ok,mesh90to90LowPart108_ok⟩

private def mesh90to90LowPart98 : Tree := .split .s mesh90to90LowPart99 mesh90to90LowPart104
private theorem mesh90to90LowPart98_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart98 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart99_ok,mesh90to90LowPart104_ok⟩

private def mesh90to90LowPart96 : Tree := .split .a mesh90to90LowPart97 mesh90to90LowPart98
private theorem mesh90to90LowPart96_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart96 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨29/32,117/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart97_ok,mesh90to90LowPart98_ok⟩

private def mesh90to90LowPart112 : Tree := centroidTree%
  "6761281118"
private theorem mesh90to90LowPart112_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart112 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart113 : Tree := centroidTree%
  "6778058255 6778058249 6794835462 s 6778058249 6794835462 s r s 33614935 r 6794835436 62952 62934 a s 6794835436 62952 62934 a s r 33614935 r 62949 62931 a 62946 62929 a s 62949"
  "62931 a 62946 62929 a s r 33614853 r s a"
private theorem mesh90to90LowPart113_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart113 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart111 : Tree := .split .a mesh90to90LowPart112 mesh90to90LowPart113
private theorem mesh90to90LowPart111_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart111 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart112_ok,mesh90to90LowPart113_ok⟩

private def mesh90to90LowPart115 : Tree := centroidTree%
  "6778058314 6778058279 6794835489 6794835487 s 6794835489 6794835487 s r s 33614770 r a"
private theorem mesh90to90LowPart115_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart115 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart117 : Tree := centroidTree%
  "62979 62961 a 62976 62958 a s 62979 62961 a 62976 62958 a s r 62973 62956 a 62971 62953 a s 62973 62956 a 62971 62953 a s r s 33614770"
  "r"
private theorem mesh90to90LowPart117_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart117 ⟨⟨399/1024,805/2048⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart118 : Tree := centroidTree%
  "62944 62926 a 62941 62923 a s 62944 62926 a 62941 62923 a s r 62938 62920 a 62935 62918 a s 62938 62920 a 62935 62918 a s r s 33614770"
  "r"
private theorem mesh90to90LowPart118_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart118 ⟨⟨805/2048,203/512⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart116 : Tree := .split .a mesh90to90LowPart117 mesh90to90LowPart118
private theorem mesh90to90LowPart116_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart116 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart117_ok,mesh90to90LowPart118_ok⟩

private def mesh90to90LowPart114 : Tree := .split .a mesh90to90LowPart115 mesh90to90LowPart116
private theorem mesh90to90LowPart114_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart114 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart115_ok,mesh90to90LowPart116_ok⟩

private def mesh90to90LowPart110 : Tree := .split .s mesh90to90LowPart111 mesh90to90LowPart114
private theorem mesh90to90LowPart110_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart110 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart111_ok,mesh90to90LowPart114_ok⟩

private def mesh90to90LowPart122 : Tree := centroidTree%
  "62919 62902 a 62917 62899 a s 62919 62902 a 62917 62899 a s r 62914 62896 a 62911 62893 a s 62914 62896 a 62911 62893 a s r s 33614935"
  "r"
private theorem mesh90to90LowPart122_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart122 ⟨⟨203/512,819/2048⟩,⟨0,1⟩,⟨117/128,235/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart123 : Tree := centroidTree%
  "62913 62908 62891 a 62910 s r 62908 s 33614770 r"
private theorem mesh90to90LowPart123_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart123 ⟨⟨203/512,819/2048⟩,⟨0,1⟩,⟨235/256,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart121 : Tree := .split .s mesh90to90LowPart122 mesh90to90LowPart123
private theorem mesh90to90LowPart121_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart121 ⟨⟨203/512,819/2048⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart122_ok,mesh90to90LowPart123_ok⟩

private def mesh90to90LowPart124 : Tree := centroidTree%
  "62884 62866 a 62886 s 62884 62866 a 62886 s r 62884 s 33614935 r 62878 s"
private theorem mesh90to90LowPart124_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart124 ⟨⟨819/2048,413/1024⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart120 : Tree := .split .a mesh90to90LowPart121 mesh90to90LowPart124
private theorem mesh90to90LowPart120_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart120 ⟨⟨203/512,413/1024⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart121_ok,mesh90to90LowPart124_ok⟩

private def mesh90to90LowPart125 : Tree := centroidTree%
  "62854 62818 a 62848 62813 a s 33614935 r 62842 62807 a 62837 62801 a s 33614770 r s"
private theorem mesh90to90LowPart125_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart125 ⟨⟨413/1024,105/256⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart119 : Tree := .split .a mesh90to90LowPart120 mesh90to90LowPart125
private theorem mesh90to90LowPart119_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart119 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart120_ok,mesh90to90LowPart125_ok⟩

private def mesh90to90LowPart109 : Tree := .split .a mesh90to90LowPart110 mesh90to90LowPart119
private theorem mesh90to90LowPart109_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart109 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨117/128,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart110_ok,mesh90to90LowPart119_ok⟩

private def mesh90to90LowPart95 : Tree := .split .s mesh90to90LowPart96 mesh90to90LowPart109
private theorem mesh90to90LowPart95_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart95 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart96_ok,mesh90to90LowPart109_ok⟩

private def mesh90to90LowPart128 : Tree := centroidTree%
  "62806 62771 a 62800 62765 a s 33615264 r 62795 62759 a 62789 62753 a s 33615100 r s 62783 62747 a 62777 62741 a s 33614935 r 62781 33614770 r s"
  "s"
private theorem mesh90to90LowPart128_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart128 ⟨⟨105/256,427/1024⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart129 : Tree := centroidTree%
  "62735 62700 a 62729 62694 a s 33615264 r 62723 62688 a 62728 s 33615100 r s 62722 s"
private theorem mesh90to90LowPart129_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart129 ⟨⟨427/1024,217/512⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart127 : Tree := .split .a mesh90to90LowPart128 mesh90to90LowPart129
private theorem mesh90to90LowPart127_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart127 ⟨⟨105/256,217/512⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart128_ok,mesh90to90LowPart129_ok⟩

private def mesh90to90LowPart130 : Tree := centroidTree%
  "62675 62603 a 62662 62590 a s 62650 62578 a 62638 62565 a s s"
private theorem mesh90to90LowPart130_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart130 ⟨⟨217/512,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart126 : Tree := .split .a mesh90to90LowPart127 mesh90to90LowPart130
private theorem mesh90to90LowPart126_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart126 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart127_ok,mesh90to90LowPart130_ok⟩

private def mesh90to90LowPart94 : Tree := .split .a mesh90to90LowPart95 mesh90to90LowPart126
private theorem mesh90to90LowPart94_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart94 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,59/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart95_ok,mesh90to90LowPart126_ok⟩

private def mesh90to90LowPart137 : Tree := centroidTree%
  "6794835519 6778058293 63015 a 63030 63013 a s 6778058293 63015 a 63030 63013 a s r 33614522 r s"
private theorem mesh90to90LowPart137_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart137 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart138 : Tree := centroidTree%
  "63003 62985 a 63000 62983 a s 63003 62985 a 63000 62983 a s r 62998 62980 a 62995 62977 a s 62998 62980 a 62995 62977 a s r s 33614604"
  "r"
private theorem mesh90to90LowPart138_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart138 ⟨⟨791/2048,399/1024⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart136 : Tree := .split .a mesh90to90LowPart137 mesh90to90LowPart138
private theorem mesh90to90LowPart136_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart136 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart137_ok,mesh90to90LowPart138_ok⟩

private def mesh90to90LowPart139 : Tree := centroidTree%
  "62968 62950 a 62965 62947 a s 62968 62950 a 62965 62947 a s r 62962 62945 a 62965 s 62962 62945 a 62965 s r s 33614604 r 62937 a"
private theorem mesh90to90LowPart139_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart139 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart135 : Tree := .split .a mesh90to90LowPart136 mesh90to90LowPart139
private theorem mesh90to90LowPart135_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart135 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨59/64,237/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart136_ok,mesh90to90LowPart139_ok⟩

private def mesh90to90LowPart142 : Tree := centroidTree%
  "63028 63010 a 63025 63007 a s 63028 63010 a 63025 63007 a s r 63022 63005 a 63020 63002 a s 63022 63005 a 63020 63002 a s r s 33614438"
  "r"
private theorem mesh90to90LowPart142_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart142 ⟨⟨49/128,791/2048⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart143 : Tree := centroidTree%
  "62992 62975 a 62990 62972 a s 62992 62975 a 62990 62972 a s r 62992 s 33614438 r"
private theorem mesh90to90LowPart143_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart143 ⟨⟨791/2048,399/1024⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart141 : Tree := .split .a mesh90to90LowPart142 mesh90to90LowPart143
private theorem mesh90to90LowPart141_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart141 ⟨⟨49/128,399/1024⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart142_ok,mesh90to90LowPart143_ok⟩

private def mesh90to90LowPart144 : Tree := centroidTree%
  "62962 62926 a 62956 62921 a s 33614438 r"
private theorem mesh90to90LowPart144_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart144 ⟨⟨399/1024,203/512⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart140 : Tree := .split .a mesh90to90LowPart141 mesh90to90LowPart144
private theorem mesh90to90LowPart140_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart140 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨237/256,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart141_ok,mesh90to90LowPart144_ok⟩

private def mesh90to90LowPart134 : Tree := .split .s mesh90to90LowPart135 mesh90to90LowPart140
private theorem mesh90to90LowPart134_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart134 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart135_ok,mesh90to90LowPart140_ok⟩

private def mesh90to90LowPart145 : Tree := centroidTree%
  "62902 62867 a 62896 62861 a s 33614604 r 62891 62855 a 62885 62850 a s 33614438 r s 62831 62795 a 62825 62789 a s 33614604 r 62830 s a"
private theorem mesh90to90LowPart145_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart145 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart133 : Tree := .split .a mesh90to90LowPart134 mesh90to90LowPart145
private theorem mesh90to90LowPart133_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart133 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨59/64,119/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart134_ok,mesh90to90LowPart145_ok⟩

private def mesh90to90LowPart147 : Tree := centroidTree%
  "63017 62999 a 63019 s 63017 62999 a 63014 62997 a s r 63016 s 33614272 r 63011 s 62986 a 62951 62915 a 62946 62910 a s 33614272 r 62940 62904"
  "a 62935 62899 a s 33614105 r s a"
private theorem mesh90to90LowPart147_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart147 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart148 : Tree := centroidTree%
  "62880 62844 a 62884 s 33614272 r 62879 s 62818 a"
private theorem mesh90to90LowPart148_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart148 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart146 : Tree := .split .a mesh90to90LowPart147 mesh90to90LowPart148
private theorem mesh90to90LowPart146_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart146 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨119/128,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart147_ok,mesh90to90LowPart148_ok⟩

private def mesh90to90LowPart132 : Tree := .split .s mesh90to90LowPart133 mesh90to90LowPart146
private theorem mesh90to90LowPart132_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart132 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart133_ok,mesh90to90LowPart146_ok⟩

private def mesh90to90LowPart149 : Tree := centroidTree%
  "62770 62698 a 62758 62686 a s 62746 62674 a 62734 62661 a s s 62625 62552 a 62613 62540 a s 62622 s a"
private theorem mesh90to90LowPart149_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart149 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart131 : Tree := .split .a mesh90to90LowPart132 mesh90to90LowPart149
private theorem mesh90to90LowPart131_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart131 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨59/64,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart132_ok,mesh90to90LowPart149_ok⟩

private def mesh90to90LowPart93 : Tree := .split .s mesh90to90LowPart94 mesh90to90LowPart131
private theorem mesh90to90LowPart93_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart93 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart94_ok,mesh90to90LowPart131_ok⟩

private def mesh90to90LowPart71 : Tree := .split .a mesh90to90LowPart72 mesh90to90LowPart93
private theorem mesh90to90LowPart71_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart71 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart72_ok,mesh90to90LowPart93_ok⟩

private def mesh90to90LowPart13 : Tree := .split .s mesh90to90LowPart14 mesh90to90LowPart71
private theorem mesh90to90LowPart13_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart14_ok,mesh90to90LowPart71_ok⟩

private def mesh90to90LowPart11 : Tree := .split .a mesh90to90LowPart12 mesh90to90LowPart13
private theorem mesh90to90LowPart11_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart12_ok,mesh90to90LowPart13_ok⟩

private def mesh90to90LowPart152 : Tree := centroidTree%
  "J J J 6576732535 a J 6593509804 a s s J 6593509590 a 6576732488 6627064007 a s 6610286906 6677395640 a 6643841324 6694172841 6694172817 6744504398 a s a s s a a"
private theorem mesh90to90LowPart152_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart152 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart154 : Tree := centroidTree%
  "391717 6577387956 6610942404 522509 719087 a s s a"
private theorem mesh90to90LowPart154_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart154 ⟨⟨7/32,35/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart157 : Tree := centroidTree%
  "6594558263 6627064223 a 6628112715 6677395857 a s"
private theorem mesh90to90LowPart157_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart157 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart160 : Tree := centroidTree%
  "6677395741 6660618503 6710950085 a s"
private theorem mesh90to90LowPart160_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart160 ⟨⟨77/256,161/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart162 : Tree := centroidTree%
  "6727727242 6744504450 6761281662 s 33612409 r s"
private theorem mesh90to90LowPart162_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart162 ⟨⟨161/512,329/1024⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart164 : Tree := centroidTree%
  "6761281606 6744504378 6778058776 a s 33612581 r"
private theorem mesh90to90LowPart164_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart164 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart168 : Tree := centroidTree%
  "6778058806 6778058767 6794835966 a 6794835981 6794835964 F 6811613177 6811613168 a r s a s a"
private theorem mesh90to90LowPart168_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart168 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart170 : Tree := centroidTree%
  "6778058802 6778058796 6794835994 a s"
private theorem mesh90to90LowPart170_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart170 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart173 : Tree := centroidTree%
  "6794835977 F 6794835969 6794835968 6811613183 s 6794835968 6811613183 s r s r a"
private theorem mesh90to90LowPart173_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart173 ⟨⟨665/2048,1337/4096⟩,⟨0,1/4⟩,⟨499/512,999/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart174 : Tree := centroidTree%
  "F 6811613176 63482 63478 a s 63483 63479 a 63482 63478 a s r 63482 63477 a 63482 s 63482 63477 a 63481 63477 a s r s r F 6811613167 63474"
  "s r a"
private theorem mesh90to90LowPart174_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart174 ⟨⟨1337/4096,21/64⟩,⟨0,1/4⟩,⟨499/512,999/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart172 : Tree := .split .a mesh90to90LowPart173 mesh90to90LowPart174
private theorem mesh90to90LowPart172_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart172 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨499/512,999/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart173_ok,mesh90to90LowPart174_ok⟩

private def mesh90to90LowPart176 : Tree := centroidTree%
  "F 6794835975 6811613190 63497 63492 a s 6811613190 63497 63492 a s r s r F 63489 63485 a 63489 63485 a s 63489 63485 a 63489 63485 a s r 63489"
  "63488 63484 a 63488 63484 a s r s r a"
private theorem mesh90to90LowPart176_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart176 ⟨⟨665/2048,1337/4096⟩,⟨0,1/4⟩,⟨999/1024,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart177 : Tree := centroidTree%
  "F 63482 63481 63476 a 63481 s r 63481 s r 63473 a"
private theorem mesh90to90LowPart177_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart177 ⟨⟨1337/4096,21/64⟩,⟨0,1/4⟩,⟨999/1024,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart175 : Tree := .split .a mesh90to90LowPart176 mesh90to90LowPart177
private theorem mesh90to90LowPart175_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart175 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨999/1024,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart176_ok,mesh90to90LowPart177_ok⟩

private def mesh90to90LowPart171 : Tree := .split .s mesh90to90LowPart172 mesh90to90LowPart175
private theorem mesh90to90LowPart171_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart171 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart172_ok,mesh90to90LowPart175_ok⟩

private def mesh90to90LowPart169 : Tree := .split .a mesh90to90LowPart170 mesh90to90LowPart171
private theorem mesh90to90LowPart169_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart169 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart170_ok,mesh90to90LowPart171_ok⟩

private def mesh90to90LowPart167 : Tree := .split .s mesh90to90LowPart168 mesh90to90LowPart169
private theorem mesh90to90LowPart167_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart167 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart168_ok,mesh90to90LowPart169_ok⟩

private def mesh90to90LowPart178 : Tree := centroidTree%
  "6828390462"
private theorem mesh90to90LowPart178_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart178 ⟨⟨329/1024,21/64⟩,⟨1/4,1/2⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart166 : Tree := .split .r mesh90to90LowPart167 mesh90to90LowPart178
private theorem mesh90to90LowPart166_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart166 ⟨⟨329/1024,21/64⟩,⟨0,1/2⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart167_ok,mesh90to90LowPart178_ok⟩

private def mesh90to90LowPart179 : Tree := centroidTree%
  "33612409"
private theorem mesh90to90LowPart179_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart179 ⟨⟨329/1024,21/64⟩,⟨1/2,1⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart165 : Tree := .split .r mesh90to90LowPart166 mesh90to90LowPart179
private theorem mesh90to90LowPart165_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart165 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart166_ok,mesh90to90LowPart179_ok⟩

private def mesh90to90LowPart163 : Tree := .split .s mesh90to90LowPart164 mesh90to90LowPart165
private theorem mesh90to90LowPart163_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart163 ⟨⟨329/1024,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart164_ok,mesh90to90LowPart165_ok⟩

private def mesh90to90LowPart161 : Tree := .split .a mesh90to90LowPart162 mesh90to90LowPart163
private theorem mesh90to90LowPart161_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart161 ⟨⟨161/512,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart162_ok,mesh90to90LowPart163_ok⟩

private def mesh90to90LowPart159 : Tree := .split .a mesh90to90LowPart160 mesh90to90LowPart161
private theorem mesh90to90LowPart159_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart159 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart160_ok,mesh90to90LowPart161_ok⟩

private def mesh90to90LowPart183 : Tree := centroidTree%
  "6694172928 6744504510 a 6727727353 6744504494 6761281676 a 6761281706 6778058889 6778058883 6794836082 a s a s a s"
private theorem mesh90to90LowPart183_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart183 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart186 : Tree := centroidTree%
  "6761281650 6778058832 a 6778058862 6778058824 6794836023 a 6794836038 F 6794836021 6794836017 63536 a 63540 63536 a s 6811613234 r 6811613225 63532 63527 a s 6811613225 r a s r a s a"
  "s"
private theorem mesh90to90LowPart186_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart186 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart190 : Tree := centroidTree%
  "6794836010"
private theorem mesh90to90LowPart190_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart190 ⟨⟨329/1024,1323/4096⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart192 : Tree := centroidTree%
  "6794835990 F 6811613204 6811613204 s 6811613204 r 63510 63506 a 63510 63505 a s 6811613203 r s r s"
private theorem mesh90to90LowPart192_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart192 ⟨⟨1323/4096,2653/8192⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart193 : Tree := centroidTree%
  "F 6811613198 63504 63499 a 63503 63499 a s 6811613197 r s r F 63503 63498 a 63502 63498 a s 6811613196 r 63502 63497 a 63502 s 6828390411 r s r"
  "s"
private theorem mesh90to90LowPart193_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart193 ⟨⟨2653/8192,665/2048⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart191 : Tree := .split .a mesh90to90LowPart192 mesh90to90LowPart193
private theorem mesh90to90LowPart191_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart191 ⟨⟨1323/4096,665/2048⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart192_ok,mesh90to90LowPart193_ok⟩

private def mesh90to90LowPart189 : Tree := .split .a mesh90to90LowPart190 mesh90to90LowPart191
private theorem mesh90to90LowPart189_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart189 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart190_ok,mesh90to90LowPart191_ok⟩

private def mesh90to90LowPart195 : Tree := centroidTree%
  "F 63496 63492 a 63496 63491 a s 63496 63492 a 6811613189 s r 63496 6828390404 r s r F 63495 63494 s r s 63488 a"
private theorem mesh90to90LowPart195_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart195 ⟨⟨665/2048,1337/4096⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart196 : Tree := centroidTree%
  "F 63480 63471 a 63479 63470 a s r F 63478 63469 a 63477 63468 a s r s"
private theorem mesh90to90LowPart196_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart196 ⟨⟨1337/4096,21/64⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart194 : Tree := .split .a mesh90to90LowPart195 mesh90to90LowPart196
private theorem mesh90to90LowPart194_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart194 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart195_ok,mesh90to90LowPart196_ok⟩

private def mesh90to90LowPart188 : Tree := .split .a mesh90to90LowPart189 mesh90to90LowPart194
private theorem mesh90to90LowPart188_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart188 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨125/128,501/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart189_ok,mesh90to90LowPart194_ok⟩

private def mesh90to90LowPart200 : Tree := centroidTree%
  "F 6794836004 6811613219 6811613219 r s r F 6811613211 63517 63513 a s 6811613211 r 63517 63513 a 63516 63512 a s 6811613210 r s r a"
private theorem mesh90to90LowPart200_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart200 ⟨⟨329/1024,1323/4096⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart201 : Tree := centroidTree%
  "F 63509 63505 a 63509 63504 a s 6828390418 r 63509 6828390417 r s r F 63502 6828390410 r 63501 s r a"
private theorem mesh90to90LowPart201_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart201 ⟨⟨1323/4096,665/2048⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart199 : Tree := .split .a mesh90to90LowPart200 mesh90to90LowPart201
private theorem mesh90to90LowPart199_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart199 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨501/512,1003/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart200_ok,mesh90to90LowPart201_ok⟩

private def mesh90to90LowPart203 : Tree := centroidTree%
  "F 63524 63520 a 63524 63520 a s 6811613218 r 63523 63519 a 63523 63519 a s 6811613217 r s r F 63516 63512 a 63516 s 6828390425 r 63516 6828390424 r"
  "s r a"
private theorem mesh90to90LowPart203_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart203 ⟨⟨329/1024,1323/4096⟩,⟨0,1/4⟩,⟨1003/1024,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart204 : Tree := centroidTree%
  "F 63508 63500 a 63507 63499 a s r"
private theorem mesh90to90LowPart204_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart204 ⟨⟨1323/4096,665/2048⟩,⟨0,1/4⟩,⟨1003/1024,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart202 : Tree := .split .a mesh90to90LowPart203 mesh90to90LowPart204
private theorem mesh90to90LowPart202_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart202 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨1003/1024,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart203_ok,mesh90to90LowPart204_ok⟩

private def mesh90to90LowPart198 : Tree := .split .s mesh90to90LowPart199 mesh90to90LowPart202
private theorem mesh90to90LowPart198_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart198 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart199_ok,mesh90to90LowPart202_ok⟩

private def mesh90to90LowPart205 : Tree := centroidTree%
  "F 63493 63484 a 63492 63483 a s r F 63491 63482 a 63490 63481 a s r s F 63476 63467 a 63475 63466 a s r F 63474 63465 a"
  "63473 63464 a s r s a"
private theorem mesh90to90LowPart205_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart205 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart197 : Tree := .split .a mesh90to90LowPart198 mesh90to90LowPart205
private theorem mesh90to90LowPart197_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart197 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨501/512,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart198_ok,mesh90to90LowPart205_ok⟩

private def mesh90to90LowPart187 : Tree := .split .s mesh90to90LowPart188 mesh90to90LowPart197
private theorem mesh90to90LowPart187_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart187 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart188_ok,mesh90to90LowPart197_ok⟩

private def mesh90to90LowPart185 : Tree := .split .a mesh90to90LowPart186 mesh90to90LowPart187
private theorem mesh90to90LowPart185_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart185 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart186_ok,mesh90to90LowPart187_ok⟩

private def mesh90to90LowPart209 : Tree := centroidTree%
  "6778058854 6794836053 a 6778058852 6794836051 a s"
private theorem mesh90to90LowPart209_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart209 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart212 : Tree := centroidTree%
  "F 6794836034 6794836024 6811613236 63543 6811613235 r s a a r"
private theorem mesh90to90LowPart212_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart212 ⟨⟨651/2048,1309/4096⟩,⟨0,1/4⟩,⟨251/256,1005/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart213 : Tree := centroidTree%
  "F 63540 63535 a 63539 63535 a s 6811613233 r 63539 63534 a 63538 63534 a s 6828390448 r s 63531 63527 a 63531 63526 a s 6811613224 r 63530 63526 a"
  "63530 63525 a s 6828390439 r s a r"
private theorem mesh90to90LowPart213_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart213 ⟨⟨1309/4096,329/1024⟩,⟨0,1/4⟩,⟨251/256,1005/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart211 : Tree := .split .a mesh90to90LowPart212 mesh90to90LowPart213
private theorem mesh90to90LowPart211_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart211 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨251/256,1005/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart212_ok,mesh90to90LowPart213_ok⟩

private def mesh90to90LowPart215 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart215_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart215 ⟨⟨651/2048,329/1024⟩,⟨0,1/8⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart218 : Tree := centroidTree%
  "6794836031 6811613243 a 6794836030 63550 a s 6794836030 63550 a 63553 63549 a s s 63546 63542 a 63546 63542 a s 63545 63541 a 63545 63541 a s s a"
private theorem mesh90to90LowPart218_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart218 ⟨⟨651/2048,1309/4096⟩,⟨1/8,3/16⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart219 : Tree := centroidTree%
  "63538 63533 a 63537 63533 a s 63537 63532 a 63536 63532 a s s 63529 63525 a 63529 63524 a s 63529 s a"
private theorem mesh90to90LowPart219_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart219 ⟨⟨1309/4096,329/1024⟩,⟨1/8,3/16⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart217 : Tree := .split .a mesh90to90LowPart218 mesh90to90LowPart219
private theorem mesh90to90LowPart217_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart217 ⟨⟨651/2048,329/1024⟩,⟨1/8,3/16⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart218_ok,mesh90to90LowPart219_ok⟩

private def mesh90to90LowPart220 : Tree := centroidTree%
  "6828390470"
private theorem mesh90to90LowPart220_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart220 ⟨⟨651/2048,329/1024⟩,⟨3/16,1/4⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart216 : Tree := .split .r mesh90to90LowPart217 mesh90to90LowPart220
private theorem mesh90to90LowPart216_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart216 ⟨⟨651/2048,329/1024⟩,⟨1/8,1/4⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart217_ok,mesh90to90LowPart220_ok⟩

private def mesh90to90LowPart214 : Tree := .split .r mesh90to90LowPart215 mesh90to90LowPart216
private theorem mesh90to90LowPart214_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart214 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨1005/1024,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart215_ok,mesh90to90LowPart216_ok⟩

private def mesh90to90LowPart210 : Tree := .split .s mesh90to90LowPart211 mesh90to90LowPart214
private theorem mesh90to90LowPart210_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart210 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart211_ok,mesh90to90LowPart214_ok⟩

private def mesh90to90LowPart208 : Tree := .split .a mesh90to90LowPart209 mesh90to90LowPart210
private theorem mesh90to90LowPart208_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart208 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart209_ok,mesh90to90LowPart210_ok⟩

private def mesh90to90LowPart223 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart223_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart223 ⟨⟨161/512,651/2048⟩,⟨0,1/8⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart226 : Tree := centroidTree%
  "6794836066 6794836047 6811613254 63557 a 6811613253 63557 a s a 6794836046 6811613261 6811613256 a s F 6811613253 63560 s r 63560 s 63556 a a s a"
private theorem mesh90to90LowPart226_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart226 ⟨⟨161/512,651/2048⟩,⟨1/8,3/16⟩,⟨503/512,1007/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart228 : Tree := centroidTree%
  "6794836064 6794836061 6811613268 6811613264 a 6811613267 6811613263 a s a s"
private theorem mesh90to90LowPart228_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart228 ⟨⟨161/512,1295/4096⟩,⟨1/8,3/16⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart229 : Tree := centroidTree%
  "6811613260 F 6811613260 63567 63565 a s r s 63567 s 6811613256 63563 s 63563 s a 63560 63555 a 63559 63555 a s 63559 63554 a 63558 63554 a s s"
  "a"
private theorem mesh90to90LowPart229_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart229 ⟨⟨1295/4096,651/2048⟩,⟨1/8,3/16⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart227 : Tree := .split .a mesh90to90LowPart228 mesh90to90LowPart229
private theorem mesh90to90LowPart227_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart227 ⟨⟨161/512,651/2048⟩,⟨1/8,3/16⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart228_ok,mesh90to90LowPart229_ok⟩

private def mesh90to90LowPart225 : Tree := .split .s mesh90to90LowPart226 mesh90to90LowPart227
private theorem mesh90to90LowPart225_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart225 ⟨⟨161/512,651/2048⟩,⟨1/8,3/16⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart226_ok,mesh90to90LowPart227_ok⟩

private def mesh90to90LowPart230 : Tree := centroidTree%
  "6828390502"
private theorem mesh90to90LowPart230_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart230 ⟨⟨161/512,651/2048⟩,⟨3/16,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart224 : Tree := .split .r mesh90to90LowPart225 mesh90to90LowPart230
private theorem mesh90to90LowPart224_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart224 ⟨⟨161/512,651/2048⟩,⟨1/8,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart225_ok,mesh90to90LowPart230_ok⟩

private def mesh90to90LowPart222 : Tree := .split .r mesh90to90LowPart223 mesh90to90LowPart224
private theorem mesh90to90LowPart222_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart222 ⟨⟨161/512,651/2048⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart223_ok,mesh90to90LowPart224_ok⟩

private def mesh90to90LowPart232 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart232_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart232 ⟨⟨651/2048,329/1024⟩,⟨0,1/8⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart235 : Tree := centroidTree%
  "63553 63549 a 63553 63548 a s 63552 63548 a 63552 63547 a s s 63544 63540 a 63544 63540 a s 63543 63539 a 63543 63539 a s s a 63536"
  "63531 a 63536 s 63536 s 63528 a a"
private theorem mesh90to90LowPart235_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart235 ⟨⟨651/2048,329/1024⟩,⟨1/8,3/16⟩,⟨503/512,1007/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart236 : Tree := centroidTree%
  "63551 63547 a 63551 63546 a s 63550 63546 a 63550 63545 a s s 63543 a 63535 63526 a 63534 63525 a s a"
private theorem mesh90to90LowPart236_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart236 ⟨⟨651/2048,329/1024⟩,⟨1/8,3/16⟩,⟨1007/1024,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart234 : Tree := .split .s mesh90to90LowPart235 mesh90to90LowPart236
private theorem mesh90to90LowPart234_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart234 ⟨⟨651/2048,329/1024⟩,⟨1/8,3/16⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart235_ok,mesh90to90LowPart236_ok⟩

private def mesh90to90LowPart237 : Tree := centroidTree%
  "6861944900"
private theorem mesh90to90LowPart237_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart237 ⟨⟨651/2048,329/1024⟩,⟨3/16,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart233 : Tree := .split .r mesh90to90LowPart234 mesh90to90LowPart237
private theorem mesh90to90LowPart233_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart233 ⟨⟨651/2048,329/1024⟩,⟨1/8,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart234_ok,mesh90to90LowPart237_ok⟩

private def mesh90to90LowPart231 : Tree := .split .r mesh90to90LowPart232 mesh90to90LowPart233
private theorem mesh90to90LowPart231_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart231 ⟨⟨651/2048,329/1024⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart232_ok,mesh90to90LowPart233_ok⟩

private def mesh90to90LowPart221 : Tree := .split .a mesh90to90LowPart222 mesh90to90LowPart231
private theorem mesh90to90LowPart221_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart221 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart222_ok,mesh90to90LowPart231_ok⟩

private def mesh90to90LowPart207 : Tree := .split .s mesh90to90LowPart208 mesh90to90LowPart221
private theorem mesh90to90LowPart207_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart207 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart208_ok,mesh90to90LowPart221_ok⟩

private def mesh90to90LowPart241 : Tree := centroidTree%
  "F 63522 63518 a 63523 s 6828390432 r 63523 6828390431 r s r F 63522 6845167646 r 63521 s r s F 63515 63514 s r 63513 s a"
private theorem mesh90to90LowPart241_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart241 ⟨⟨329/1024,1323/4096⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart242 : Tree := centroidTree%
  "F 63506 63498 a 63505 63497 a s r F 63504 63496 a 63503 63495 a s r s"
private theorem mesh90to90LowPart242_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart242 ⟨⟨1323/4096,665/2048⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart240 : Tree := .split .a mesh90to90LowPart241 mesh90to90LowPart242
private theorem mesh90to90LowPart240_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart240 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart241_ok,mesh90to90LowPart242_ok⟩

private def mesh90to90LowPart243 : Tree := centroidTree%
  "F 63489 63480 a 63488 63479 a s r F 63487 63478 a 63486 63477 a s r s F 63472 63463 a 63473 s r 63472 s a"
private theorem mesh90to90LowPart243_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart243 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart239 : Tree := .split .a mesh90to90LowPart240 mesh90to90LowPart243
private theorem mesh90to90LowPart239_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart239 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨251/256,503/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart240_ok,mesh90to90LowPart243_ok⟩

private def mesh90to90LowPart244 : Tree := centroidTree%
  "F 63520 63511 a 63519 63510 a s 63518 63509 a 63517 63508 a s s 63502 63494 a 63501 63493 a s 63500 63491 a 63501 s s a 63487 63470"
  "a 63485 63468 a s a 6962608170 r r"
private theorem mesh90to90LowPart244_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart244 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨503/512,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart238 : Tree := .split .s mesh90to90LowPart239 mesh90to90LowPart244
private theorem mesh90to90LowPart238_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart238 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart239_ok,mesh90to90LowPart244_ok⟩

private def mesh90to90LowPart206 : Tree := .split .a mesh90to90LowPart207 mesh90to90LowPart238
private theorem mesh90to90LowPart206_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart206 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart207_ok,mesh90to90LowPart238_ok⟩

private def mesh90to90LowPart184 : Tree := .split .s mesh90to90LowPart185 mesh90to90LowPart206
private theorem mesh90to90LowPart184_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart184 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart185_ok,mesh90to90LowPart206_ok⟩

private def mesh90to90LowPart182 : Tree := .split .a mesh90to90LowPart183 mesh90to90LowPart184
private theorem mesh90to90LowPart182_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart182 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart183_ok,mesh90to90LowPart184_ok⟩

private def mesh90to90LowPart245 : Tree := centroidTree%
  "6962608429"
private theorem mesh90to90LowPart245_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart245 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart181 : Tree := .split .r mesh90to90LowPart182 mesh90to90LowPart245
private theorem mesh90to90LowPart181_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart181 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart182_ok,mesh90to90LowPart245_ok⟩

private def mesh90to90LowPart246 : Tree := centroidTree%
  "33612237"
private theorem mesh90to90LowPart246_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart246 ⟨⟨77/256,21/64⟩,⟨1/2,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart180 : Tree := .split .r mesh90to90LowPart181 mesh90to90LowPart246
private theorem mesh90to90LowPart180_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart180 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart181_ok,mesh90to90LowPart246_ok⟩

private def mesh90to90LowPart158 : Tree := .split .s mesh90to90LowPart159 mesh90to90LowPart180
private theorem mesh90to90LowPart158_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart158 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart159_ok,mesh90to90LowPart180_ok⟩

private def mesh90to90LowPart156 : Tree := .split .a mesh90to90LowPart157 mesh90to90LowPart158
private theorem mesh90to90LowPart156_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart156 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart157_ok,mesh90to90LowPart158_ok⟩

private def mesh90to90LowPart249 : Tree := centroidTree%
  "6661667166 6695221608 915639 1112310 a s s"
private theorem mesh90to90LowPart249_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart249 ⟨⟨35/128,147/512⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart253 : Tree := centroidTree%
  "6712260951 6710950196 6727727405 6727727394 6761281793 a s s a"
private theorem mesh90to90LowPart253_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart253 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart255 : Tree := centroidTree%
  "6745815394 F 6744504607 6778059005 a 6778059036 6778058998 6794836197 a 6794836212 6794836195 6794836193 6794836184 a s a s a s r a"
private theorem mesh90to90LowPart255_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart255 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart257 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart257_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart257 ⟨⟨147/512,77/256⟩,⟨0,1/8⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart259 : Tree := centroidTree%
  "1243372 6762592549 a 1243378 6779369770 a s"
private theorem mesh90to90LowPart259_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart259 ⟨⟨147/512,301/1024⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart262 : Tree := centroidTree%
  "6778059032 6778059026 6794836226 6794836223 6794836214 a s a s"
private theorem mesh90to90LowPart262_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart262 ⟨⟨301/1024,609/2048⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart263 : Tree := centroidTree%
  "6794836209 6794836200 a 6794836208 F 6811613415 r a s F 6811613408 r F 6811613399 r a F 6811613407 r 6811613398 a s a 6794836207 6811613414 a 6811613422 6811613413 a s 6828390622 6828390613"
  "a 6828390623 s a s"
private theorem mesh90to90LowPart263_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart263 ⟨⟨609/2048,77/256⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart261 : Tree := .split .a mesh90to90LowPart262 mesh90to90LowPart263
private theorem mesh90to90LowPart261_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart261 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨255/256,511/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart262_ok,mesh90to90LowPart263_ok⟩

private def mesh90to90LowPart264 : Tree := centroidTree%
  "6794836241 6794836222 6811613430 a F s a F s 6828390639 6845167838 a F s a"
private theorem mesh90to90LowPart264_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart264 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨511/512,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart260 : Tree := .split .s mesh90to90LowPart261 mesh90to90LowPart264
private theorem mesh90to90LowPart260_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart260 ⟨⟨301/1024,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart261_ok,mesh90to90LowPart264_ok⟩

private def mesh90to90LowPart258 : Tree := .split .a mesh90to90LowPart259 mesh90to90LowPart260
private theorem mesh90to90LowPart258_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart258 ⟨⟨147/512,77/256⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart259_ok,mesh90to90LowPart260_ok⟩

private def mesh90to90LowPart256 : Tree := .split .r mesh90to90LowPart257 mesh90to90LowPart258
private theorem mesh90to90LowPart256_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart256 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart257_ok,mesh90to90LowPart258_ok⟩

private def mesh90to90LowPart254 : Tree := .split .s mesh90to90LowPart255 mesh90to90LowPart256
private theorem mesh90to90LowPart254_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart254 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart255_ok,mesh90to90LowPart256_ok⟩

private def mesh90to90LowPart252 : Tree := .split .s mesh90to90LowPart253 mesh90to90LowPart254
private theorem mesh90to90LowPart252_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart252 ⟨⟨147/512,77/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart253_ok,mesh90to90LowPart254_ok⟩

private def mesh90to90LowPart265 : Tree := centroidTree%
  "6861945220"
private theorem mesh90to90LowPart265_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart265 ⟨⟨147/512,77/256⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart251 : Tree := .split .r mesh90to90LowPart252 mesh90to90LowPart265
private theorem mesh90to90LowPart251_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart251 ⟨⟨147/512,77/256⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart252_ok,mesh90to90LowPart265_ok⟩

private def mesh90to90LowPart266 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart266_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart266 ⟨⟨147/512,77/256⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart250 : Tree := .split .r mesh90to90LowPart251 mesh90to90LowPart266
private theorem mesh90to90LowPart250_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart250 ⟨⟨147/512,77/256⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart251_ok,mesh90to90LowPart266_ok⟩

private def mesh90to90LowPart248 : Tree := .split .a mesh90to90LowPart249 mesh90to90LowPart250
private theorem mesh90to90LowPart248_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart248 ⟨⟨35/128,77/256⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart249_ok,mesh90to90LowPart250_ok⟩

private def mesh90to90LowPart273 : Tree := centroidTree%
  "6744504562 6744504551 6778058949 a s"
private theorem mesh90to90LowPart273_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart273 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart276 : Tree := centroidTree%
  "6778058919"
private theorem mesh90to90LowPart276_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart276 ⟨⟨315/1024,637/2048⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart278 : Tree := centroidTree%
  "6794836097 6794836080 a"
private theorem mesh90to90LowPart278_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart278 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart280 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart280_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart280 ⟨⟨637/2048,161/512⟩,⟨0,1/8⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart283 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart283_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart283 ⟨⟨637/2048,161/512⟩,⟨1/8,5/32⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart285 : Tree := centroidTree%
  "6794836095 6794836092 6794836083 6794836082 6811613294 a s a s"
private theorem mesh90to90LowPart285_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart285 ⟨⟨637/2048,1281/4096⟩,⟨5/32,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart287 : Tree := centroidTree%
  "6794836075 6811613286 a 6794836074 6811613286 a s 6811613282 6811613278 a 6811613282 6811613277 a s a"
private theorem mesh90to90LowPart287_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart287 ⟨⟨1281/4096,161/512⟩,⟨5/32,3/16⟩,⟨1009/1024,2019/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart288 : Tree := centroidTree%
  "6794836074 6811613285 6794836069 63591 a s a 6811613289 63592 63590 a 63592 63590 a s a s 6811613281 6811613277 a 63588 63586 a 63588 63586 a s 63584 a s a"
private theorem mesh90to90LowPart288_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart288 ⟨⟨1281/4096,161/512⟩,⟨5/32,3/16⟩,⟨2019/2048,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart286 : Tree := .split .s mesh90to90LowPart287 mesh90to90LowPart288
private theorem mesh90to90LowPart286_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart286 ⟨⟨1281/4096,161/512⟩,⟨5/32,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart287_ok,mesh90to90LowPart288_ok⟩

private def mesh90to90LowPart284 : Tree := .split .a mesh90to90LowPart285 mesh90to90LowPart286
private theorem mesh90to90LowPart284_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart284 ⟨⟨637/2048,161/512⟩,⟨5/32,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart285_ok,mesh90to90LowPart286_ok⟩

private def mesh90to90LowPart282 : Tree := .split .r mesh90to90LowPart283 mesh90to90LowPart284
private theorem mesh90to90LowPart282_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart282 ⟨⟨637/2048,161/512⟩,⟨1/8,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart283_ok,mesh90to90LowPart284_ok⟩

private def mesh90to90LowPart289 : Tree := centroidTree%
  "6811613315"
private theorem mesh90to90LowPart289_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart289 ⟨⟨637/2048,161/512⟩,⟨3/16,1/4⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart281 : Tree := .split .r mesh90to90LowPart282 mesh90to90LowPart289
private theorem mesh90to90LowPart281_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart281 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart282_ok,mesh90to90LowPart289_ok⟩

private def mesh90to90LowPart279 : Tree := .split .r mesh90to90LowPart280 mesh90to90LowPart281
private theorem mesh90to90LowPart279_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart279 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart280_ok,mesh90to90LowPart281_ok⟩

private def mesh90to90LowPart277 : Tree := .split .s mesh90to90LowPart278 mesh90to90LowPart279
private theorem mesh90to90LowPart277_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart277 ⟨⟨637/2048,161/512⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart278_ok,mesh90to90LowPart279_ok⟩

private def mesh90to90LowPart275 : Tree := .split .a mesh90to90LowPart276 mesh90to90LowPart277
private theorem mesh90to90LowPart275_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart275 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart276_ok,mesh90to90LowPart277_ok⟩

private def mesh90to90LowPart291 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart291_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart291 ⟨⟨315/1024,161/512⟩,⟨0,1/8⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart294 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart294_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart294 ⟨⟨315/1024,161/512⟩,⟨1/8,5/32⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart296 : Tree := centroidTree%
  "6778058911 6794836110 a 6794836125 6794836108 6794836105 6811613312 6811613307 a 6811613312 s a s a s"
private theorem mesh90to90LowPart296_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart296 ⟨⟨315/1024,637/2048⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart299 : Tree := centroidTree%
  "6794836091 6794836081 6811613293 a 6794836081 6811613293 6811613292 6811613290 a s a s a 6794836090 6794836088 6811613300 a s 6794836080 6811613292 63597 a 6811613292 s a 6811613296 6811613292 a s a s"
private theorem mesh90to90LowPart299_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart299 ⟨⟨637/2048,1281/4096⟩,⟨5/32,3/16⟩,⟨505/512,1011/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart301 : Tree := centroidTree%
  "6811613289 63592 63590 a 63592 63590 a s a 6811613288 63591 63589 a 6828390500 s a s 63588 63586 a 63587 63585 a s 63584 a 6828390496 63583 a s a"
private theorem mesh90to90LowPart301_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart301 ⟨⟨1281/4096,161/512⟩,⟨5/32,3/16⟩,⟨505/512,2021/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart302 : Tree := centroidTree%
  "6811613288 6828390500 a 6811613287 6828390499 a s 63587 63583 a 6828390496 s a"
private theorem mesh90to90LowPart302_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart302 ⟨⟨1281/4096,161/512⟩,⟨5/32,3/16⟩,⟨2021/2048,1011/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart300 : Tree := .split .s mesh90to90LowPart301 mesh90to90LowPart302
private theorem mesh90to90LowPart300_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart300 ⟨⟨1281/4096,161/512⟩,⟨5/32,3/16⟩,⟨505/512,1011/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart301_ok,mesh90to90LowPart302_ok⟩

private def mesh90to90LowPart298 : Tree := .split .a mesh90to90LowPart299 mesh90to90LowPart300
private theorem mesh90to90LowPart298_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart298 ⟨⟨637/2048,161/512⟩,⟨5/32,3/16⟩,⟨505/512,1011/1024⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart299_ok,mesh90to90LowPart300_ok⟩

private def mesh90to90LowPart303 : Tree := centroidTree%
  "6794836088 6811613300 a 6794836088 6811613299 a s 6811613295 6811613291 a 6828390512 s a 6811613304 6828390511 a s 6828390504 6828390495 a 6845167719 F a s a"
private theorem mesh90to90LowPart303_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart303 ⟨⟨637/2048,161/512⟩,⟨5/32,3/16⟩,⟨1011/1024,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart297 : Tree := .split .s mesh90to90LowPart298 mesh90to90LowPart303
private theorem mesh90to90LowPart297_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart297 ⟨⟨637/2048,161/512⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart298_ok,mesh90to90LowPart303_ok⟩

private def mesh90to90LowPart295 : Tree := .split .a mesh90to90LowPart296 mesh90to90LowPart297
private theorem mesh90to90LowPart295_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart295 ⟨⟨315/1024,161/512⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart296_ok,mesh90to90LowPart297_ok⟩

private def mesh90to90LowPart293 : Tree := .split .r mesh90to90LowPart294 mesh90to90LowPart295
private theorem mesh90to90LowPart293_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart293 ⟨⟨315/1024,161/512⟩,⟨1/8,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart294_ok,mesh90to90LowPart295_ok⟩

private def mesh90to90LowPart304 : Tree := centroidTree%
  "6845167787"
private theorem mesh90to90LowPart304_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart304 ⟨⟨315/1024,161/512⟩,⟨3/16,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart292 : Tree := .split .r mesh90to90LowPart293 mesh90to90LowPart304
private theorem mesh90to90LowPart292_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart292 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart293_ok,mesh90to90LowPart304_ok⟩

private def mesh90to90LowPart290 : Tree := .split .r mesh90to90LowPart291 mesh90to90LowPart292
private theorem mesh90to90LowPart290_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart290 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart291_ok,mesh90to90LowPart292_ok⟩

private def mesh90to90LowPart274 : Tree := .split .s mesh90to90LowPart275 mesh90to90LowPart290
private theorem mesh90to90LowPart274_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart274 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart275_ok,mesh90to90LowPart290_ok⟩

private def mesh90to90LowPart272 : Tree := .split .a mesh90to90LowPart273 mesh90to90LowPart274
private theorem mesh90to90LowPart272_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart272 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart273_ok,mesh90to90LowPart274_ok⟩

private def mesh90to90LowPart307 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart307_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart307 ⟨⟨77/256,315/1024⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart309 : Tree := centroidTree%
  "6761281763 6778058945 6778058939 6794836138 a s a"
private theorem mesh90to90LowPart309_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart309 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart311 : Tree := centroidTree%
  "6778058975 6778058970 6794836169 a s"
private theorem mesh90to90LowPart311_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart311 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart312 : Tree := centroidTree%
  "6794836154 6794836137 F 6811613350 r F 6811613341 r a s a 6794836150 F 6811613357 r a 6794836149 F 6811613356 r a s F 6811613349 r F 6811613340 r a F 6828390564 r"
  "F 6828390555 r a s a s"
private theorem mesh90to90LowPart312_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart312 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart310 : Tree := .split .a mesh90to90LowPart311 mesh90to90LowPart312
private theorem mesh90to90LowPart310_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart310 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart311_ok,mesh90to90LowPart312_ok⟩

private def mesh90to90LowPart308 : Tree := .split .s mesh90to90LowPart309 mesh90to90LowPart310
private theorem mesh90to90LowPart308_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart308 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart309_ok,mesh90to90LowPart310_ok⟩

private def mesh90to90LowPart306 : Tree := .split .r mesh90to90LowPart307 mesh90to90LowPart308
private theorem mesh90to90LowPart306_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart306 ⟨⟨77/256,315/1024⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart307_ok,mesh90to90LowPart308_ok⟩

private def mesh90to90LowPart314 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart314_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart314 ⟨⟨315/1024,161/512⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart318 : Tree := centroidTree%
  "6794836123 6794836104 F s F 6811613311 r F a F s a 6811613322 r F 6811613319 r F 6828390527 r a s a"
private theorem mesh90to90LowPart318_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart318 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart319 : Tree := centroidTree%
  "6794836119 F 6811613327 r a F 6811613334 r F 6811613326 r a s F 6811613318 r F 6828390526 r a F 6828390533 r F 6828390525 r a s a"
private theorem mesh90to90LowPart319_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart319 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨1013/1024,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart317 : Tree := .split .s mesh90to90LowPart318 mesh90to90LowPart319
private theorem mesh90to90LowPart317_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart317 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart318_ok,mesh90to90LowPart319_ok⟩

private def mesh90to90LowPart321 : Tree := centroidTree%
  "F 6828390519 r F 6845167727 r a F 6828390518 r F 6845167726 r a s F 6845167718 r F 6845167709 r a F 6861944933 r F 6861944924 r a s a"
private theorem mesh90to90LowPart321_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart321 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨253/256,1013/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart322 : Tree := centroidTree%
  "F 6845167733 r F 6845167725 r a F 6845167732 r F 6861944940 r a s F 6861944932 r F 6861944923 r a F 6878722147 r F 6878722138 r a s a"
private theorem mesh90to90LowPart322_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart322 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨1013/1024,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart320 : Tree := .split .s mesh90to90LowPart321 mesh90to90LowPart322
private theorem mesh90to90LowPart320_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart320 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart321_ok,mesh90to90LowPart322_ok⟩

private def mesh90to90LowPart316 : Tree := .split .a mesh90to90LowPart317 mesh90to90LowPart320
private theorem mesh90to90LowPart316_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart316 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart317_ok,mesh90to90LowPart320_ok⟩

private def mesh90to90LowPart325 : Tree := centroidTree%
  "F 6811613334 r F 6828390541 r a F 6811613333 r F 6828390540 r a s F 6828390532 r F 6845167740 r a F 6845167747 r F 6845167739 r a s a"
private theorem mesh90to90LowPart325_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart325 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨507/512,1015/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart326 : Tree := centroidTree%
  "F 6828390548 r F 6828390539 r a F 6828390547 r F 6845167754 r a s F 6845167747 r F 6861944954 r a F 6861944962 r F 6861944953 r a s a"
private theorem mesh90to90LowPart326_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart326 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨1015/1024,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart324 : Tree := .split .s mesh90to90LowPart325 mesh90to90LowPart326
private theorem mesh90to90LowPart324_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart324 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart325_ok,mesh90to90LowPart326_ok⟩

private def mesh90to90LowPart328 : Tree := centroidTree%
  "F 6861944947 r F 6861944939 r a F 6861944946 r F 6878722154 r a s F 6878722146 r 63581 a F 6895499361 r 63581 a s a"
private theorem mesh90to90LowPart328_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart328 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨507/512,1015/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart329 : Tree := centroidTree%
  "F 6878722161 r F 6878722153 r a F 6878722160 r F 6895499368 r a s 63588 63580 a 63587 63579 a s a"
private theorem mesh90to90LowPart329_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart329 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨1015/1024,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart327 : Tree := .split .s mesh90to90LowPart328 mesh90to90LowPart329
private theorem mesh90to90LowPart327_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart327 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart328_ok,mesh90to90LowPart329_ok⟩

private def mesh90to90LowPart323 : Tree := .split .a mesh90to90LowPart324 mesh90to90LowPart327
private theorem mesh90to90LowPart323_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart323 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart324_ok,mesh90to90LowPart327_ok⟩

private def mesh90to90LowPart315 : Tree := .split .s mesh90to90LowPart316 mesh90to90LowPart323
private theorem mesh90to90LowPart315_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart315 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart316_ok,mesh90to90LowPart323_ok⟩

private def mesh90to90LowPart313 : Tree := .split .r mesh90to90LowPart314 mesh90to90LowPart315
private theorem mesh90to90LowPart313_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart313 ⟨⟨315/1024,161/512⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart314_ok,mesh90to90LowPart315_ok⟩

private def mesh90to90LowPart305 : Tree := .split .a mesh90to90LowPart306 mesh90to90LowPart313
private theorem mesh90to90LowPart305_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart305 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart306_ok,mesh90to90LowPart313_ok⟩

private def mesh90to90LowPart271 : Tree := .split .s mesh90to90LowPart272 mesh90to90LowPart305
private theorem mesh90to90LowPart271_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart271 ⟨⟨77/256,161/512⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart272_ok,mesh90to90LowPart305_ok⟩

private def mesh90to90LowPart333 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart333_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart333 ⟨⟨161/512,329/1024⟩,⟨0,1/8⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart336 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart336_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart336 ⟨⟨161/512,329/1024⟩,⟨1/8,5/32⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart341 : Tree := centroidTree%
  "6794836060 6811613275 6811613271 a s 6811613267 63574 63572 a s 6811613263 a 63574 63570 a s a 6811613274 6811613270 a 6811613274 6811613274 s 6811613270 a s 63574 63570 a 63573 63569 a"
  "s a s"
private theorem mesh90to90LowPart341_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart341 ⟨⟨161/512,1295/4096⟩,⟨5/32,3/16⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart343 : Tree := centroidTree%
  "63581 63579 a 63581 63579 a s 63577 a 63581 63578 a 63580 63578 a s 63577 a s 63573 63569 a 63572 63568 a s a"
private theorem mesh90to90LowPart343_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart343 ⟨⟨161/512,1295/4096⟩,⟨5/32,3/16⟩,⟨1009/1024,2019/2048⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart344 : Tree := centroidTree%
  "63580 63578 a 63580 s 63576 a 63580 63576 a s 63572 63568 a 63571 63567 a s a"
private theorem mesh90to90LowPart344_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart344 ⟨⟨161/512,1295/4096⟩,⟨5/32,3/16⟩,⟨2019/2048,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart342 : Tree := .split .s mesh90to90LowPart343 mesh90to90LowPart344
private theorem mesh90to90LowPart342_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart342 ⟨⟨161/512,1295/4096⟩,⟨5/32,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart343_ok,mesh90to90LowPart344_ok⟩

private def mesh90to90LowPart340 : Tree := .split .s mesh90to90LowPart341 mesh90to90LowPart342
private theorem mesh90to90LowPart340_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart340 ⟨⟨161/512,1295/4096⟩,⟨5/32,3/16⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart341_ok,mesh90to90LowPart342_ok⟩

private def mesh90to90LowPart346 : Tree := centroidTree%
  "63566 63562 a 63566 63561 a s 63558 63553 a 63557 63553 a s a 63565 63561 a 63565 63560 a s 63557 63552 a 63556 63552 a s a s"
private theorem mesh90to90LowPart346_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart346 ⟨⟨1295/4096,651/2048⟩,⟨5/32,3/16⟩,⟨63/64,1009/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart347 : Tree := centroidTree%
  "63564 63560 a 63564 63560 a s 63556 63551 a 63556 s a 63563 63559 a 63563 63559 a s 63556 a s"
private theorem mesh90to90LowPart347_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart347 ⟨⟨1295/4096,651/2048⟩,⟨5/32,3/16⟩,⟨1009/1024,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart345 : Tree := .split .s mesh90to90LowPart346 mesh90to90LowPart347
private theorem mesh90to90LowPart345_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart345 ⟨⟨1295/4096,651/2048⟩,⟨5/32,3/16⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart346_ok,mesh90to90LowPart347_ok⟩

private def mesh90to90LowPart339 : Tree := .split .a mesh90to90LowPart340 mesh90to90LowPart345
private theorem mesh90to90LowPart339_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart339 ⟨⟨161/512,651/2048⟩,⟨5/32,3/16⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart340_ok,mesh90to90LowPart345_ok⟩

private def mesh90to90LowPart348 : Tree := centroidTree%
  "63549 63545 a 63549 63544 a s 63541 a 63549 63540 a s 63548 63539 a 63547 63538 a s s 63533 63524 a 63532 63523 a s 63531 63522 a 63530"
  "63521 a s s a"
private theorem mesh90to90LowPart348_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart348 ⟨⟨651/2048,329/1024⟩,⟨5/32,3/16⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart338 : Tree := .split .a mesh90to90LowPart339 mesh90to90LowPart348
private theorem mesh90to90LowPart338_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart338 ⟨⟨161/512,329/1024⟩,⟨5/32,3/16⟩,⟨63/64,505/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart339_ok,mesh90to90LowPart348_ok⟩

private def mesh90to90LowPart349 : Tree := centroidTree%
  "63580 63575 a 63579 63575 a s 63571 63567 a 6845167696 s a 6845167704 6845167695 a s 63563 63555 a 63562 63554 a s a 6845167703 63570 a F s F a"
  "s 63546 63537 a 6895499319 s 6912276519 a F s a"
private theorem mesh90to90LowPart349_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart349 ⟨⟨161/512,329/1024⟩,⟨5/32,3/16⟩,⟨505/512,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart337 : Tree := .split .s mesh90to90LowPart338 mesh90to90LowPart349
private theorem mesh90to90LowPart337_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart337 ⟨⟨161/512,329/1024⟩,⟨5/32,3/16⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart338_ok,mesh90to90LowPart349_ok⟩

private def mesh90to90LowPart335 : Tree := .split .r mesh90to90LowPart336 mesh90to90LowPart337
private theorem mesh90to90LowPart335_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart335 ⟨⟨161/512,329/1024⟩,⟨1/8,3/16⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart336_ok,mesh90to90LowPart337_ok⟩

private def mesh90to90LowPart350 : Tree := centroidTree%
  "6929053803"
private theorem mesh90to90LowPart350_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart350 ⟨⟨161/512,329/1024⟩,⟨3/16,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart334 : Tree := .split .r mesh90to90LowPart335 mesh90to90LowPart350
private theorem mesh90to90LowPart334_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart334 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart335_ok,mesh90to90LowPart350_ok⟩

private def mesh90to90LowPart332 : Tree := .split .r mesh90to90LowPart333 mesh90to90LowPart334
private theorem mesh90to90LowPart332_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart332 ⟨⟨161/512,329/1024⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart333_ok,mesh90to90LowPart334_ok⟩

private def mesh90to90LowPart352 : Tree := centroidTree%
  "F 63516 63507 a 63514 63506 a s r F 63513 63505 a 63512 63504 a s r s F 63511 63503 a 63513 s r 63512 s s 63500 63496 s"
  "a"
private theorem mesh90to90LowPart352_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart352 ⟨⟨329/1024,665/2048⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart353 : Tree := centroidTree%
  "63483 63465 a 63481 63463 a s 63479 63461 a 63477 63459 a s s"
private theorem mesh90to90LowPart353_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart353 ⟨⟨665/2048,21/64⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart351 : Tree := .split .a mesh90to90LowPart352 mesh90to90LowPart353
private theorem mesh90to90LowPart351_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart351 ⟨⟨329/1024,21/64⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart352_ok,mesh90to90LowPart353_ok⟩

private def mesh90to90LowPart331 : Tree := .split .a mesh90to90LowPart332 mesh90to90LowPart351
private theorem mesh90to90LowPart331_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart331 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨63/64,253/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart332_ok,mesh90to90LowPart351_ok⟩

private def mesh90to90LowPart355 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart355_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart355 ⟨⟨161/512,21/64⟩,⟨0,1/8⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart359 : Tree := centroidTree%
  "F 6861944917 r 63568 a F 6861944916 r 63567 a s 63559 63551 a 63558 63550 a s a F 6878722131 r 63566 a 63574 63565 a s 63558 63549 a 63557"
  "63548 a s a s"
private theorem mesh90to90LowPart359_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart359 ⟨⟨161/512,651/2048⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart360 : Tree := centroidTree%
  "63542 63534 a 63541 63533 a s 63525 63516 a 63526 s a 63540 63532 a 63539 63531 a s 63525 a s"
private theorem mesh90to90LowPart360_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart360 ⟨⟨651/2048,329/1024⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart358 : Tree := .split .a mesh90to90LowPart359 mesh90to90LowPart360
private theorem mesh90to90LowPart358_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart358 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨253/256,507/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart359_ok,mesh90to90LowPart360_ok⟩

private def mesh90to90LowPart361 : Tree := centroidTree%
  "63573 63564 a 63572 63563 a s 63556 63547 a 63555 63546 a s a 63571 63562 a 63570 63561 a s 63554 63545 a 63553 63544 a s a s 63540"
  "63539 s 63523 a 63538 63521 a s a"
private theorem mesh90to90LowPart361_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart361 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨507/512,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart357 : Tree := .split .s mesh90to90LowPart358 mesh90to90LowPart361
private theorem mesh90to90LowPart357_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart357 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart358_ok,mesh90to90LowPart361_ok⟩

private def mesh90to90LowPart362 : Tree := centroidTree%
  "63510 63492 a 63508 63490 a s 63475 63457 a 63473 63455 a s a 63506 63488 a 63504 63486 a s 63471 63453 a 63469 63451 a s a s"
private theorem mesh90to90LowPart362_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart362 ⟨⟨329/1024,21/64⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart356 : Tree := .split .a mesh90to90LowPart357 mesh90to90LowPart362
private theorem mesh90to90LowPart356_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart356 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart357_ok,mesh90to90LowPart362_ok⟩

private def mesh90to90LowPart354 : Tree := .split .r mesh90to90LowPart355 mesh90to90LowPart356
private theorem mesh90to90LowPart354_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart354 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨253/256,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart355_ok,mesh90to90LowPart356_ok⟩

private def mesh90to90LowPart330 : Tree := .split .s mesh90to90LowPart331 mesh90to90LowPart354
private theorem mesh90to90LowPart330_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart330 ⟨⟨161/512,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart331_ok,mesh90to90LowPart354_ok⟩

private def mesh90to90LowPart270 : Tree := .split .a mesh90to90LowPart271 mesh90to90LowPart330
private theorem mesh90to90LowPart270_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart270 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart271_ok,mesh90to90LowPart330_ok⟩

private def mesh90to90LowPart364 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart364_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart364 ⟨⟨77/256,21/64⟩,⟨0,1/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart370 : Tree := centroidTree%
  "6778058968 6794836167 6794836164 6794836156 a s a 6794836182 6794836163 F 6811613371 r a F 6811613378 r F 6811613370 r a s a s"
private theorem mesh90to90LowPart370_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart370 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart372 : Tree := centroidTree%
  "F 6811613364 r F 6811613355 r a F 6811613363 r F 6828390571 r a s F 6828390563 r F 6828390554 r a F 6828390562 r F 6828390553 r a s a"
private theorem mesh90to90LowPart372_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart372 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,1017/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart373 : Tree := centroidTree%
  "F 6811613362 r F 6828390570 r a F 6828390577 r F 6845167785 r a s F 6845167777 r F 6845167768 r a F 6845167776 r F 6845167768 r a s a"
private theorem mesh90to90LowPart373_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart373 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨1017/1024,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart371 : Tree := .split .s mesh90to90LowPart372 mesh90to90LowPart373
private theorem mesh90to90LowPart371_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart371 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart372_ok,mesh90to90LowPart373_ok⟩

private def mesh90to90LowPart369 : Tree := .split .a mesh90to90LowPart370 mesh90to90LowPart371
private theorem mesh90to90LowPart369_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart369 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart370_ok,mesh90to90LowPart371_ok⟩

private def mesh90to90LowPart376 : Tree := centroidTree%
  "6794836180 6794836177 F 6811613385 r a s F 6811613377 r F 6828390585 r a F 6811613376 r F 6828390584 r a s a"
private theorem mesh90to90LowPart376_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart376 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart377 : Tree := centroidTree%
  "F 6811613392 r F 6811613384 r a F 6811613392 r F 6828390599 r a s F 6828390591 r F 6845167799 r a F 6828390591 r F 6845167798 r a s a"
private theorem mesh90to90LowPart377_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart377 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart375 : Tree := .split .s mesh90to90LowPart376 mesh90to90LowPart377
private theorem mesh90to90LowPart375_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart375 ⟨⟨77/256,623/2048⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart376_ok,mesh90to90LowPart377_ok⟩

private def mesh90to90LowPart379 : Tree := centroidTree%
  "F 6828390576 r F 6845167784 r a F 6845167791 r F 6845167783 r a s F 6861944991 r F 6861944983 r a F 6861944990 r F 6861944982 r a s a"
private theorem mesh90to90LowPart379_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart379 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨509/512,1019/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart380 : Tree := centroidTree%
  "F 6845167790 r F 6861944998 r a F 6861945006 r 6861944997 a s F 6878722205 r 6878722197 a 6878722204 6878722196 a s a"
private theorem mesh90to90LowPart380_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart380 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨1019/1024,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart378 : Tree := .split .s mesh90to90LowPart379 mesh90to90LowPart380
private theorem mesh90to90LowPart378_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart378 ⟨⟨623/2048,315/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart379_ok,mesh90to90LowPart380_ok⟩

private def mesh90to90LowPart374 : Tree := .split .a mesh90to90LowPart375 mesh90to90LowPart378
private theorem mesh90to90LowPart374_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart374 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart375_ok,mesh90to90LowPart378_ok⟩

private def mesh90to90LowPart368 : Tree := .split .s mesh90to90LowPart369 mesh90to90LowPart374
private theorem mesh90to90LowPart368_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart368 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart369_ok,mesh90to90LowPart374_ok⟩

private def mesh90to90LowPart384 : Tree := centroidTree%
  "F 6845167762 r F 6845167753 r a F 6845167761 r F 6861944968 r a s F 6861944961 r F 6878722168 r a F 6861944960 r F 6878722167 r a s a"
private theorem mesh90to90LowPart384_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart384 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨127/128,1017/1024⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart385 : Tree := centroidTree%
  "F 6845167760 r F 6861944967 r a F 6861944975 r F 6878722182 r a s F 6878722175 r F 6895499382 r a F 6878722174 r F 6895499381 r a s a"
private theorem mesh90to90LowPart385_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart385 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨1017/1024,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart383 : Tree := .split .s mesh90to90LowPart384 mesh90to90LowPart385
private theorem mesh90to90LowPart383_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart383 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart384_ok,mesh90to90LowPart385_ok⟩

private def mesh90to90LowPart386 : Tree := centroidTree%
  "F 6878722159 r F 6895499367 r a F 6895499375 r 63594 a s 63586 63578 a 63585 63577 a s a F 6912276590 r 63593 a 63601 63592 a s 63584 63576"
  "a 63583 63575 a s a s"
private theorem mesh90to90LowPart386_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart386 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart382 : Tree := .split .a mesh90to90LowPart383 mesh90to90LowPart386
private theorem mesh90to90LowPart382_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart382 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart383_ok,mesh90to90LowPart386_ok⟩

private def mesh90to90LowPart388 : Tree := centroidTree%
  "F 6861944974 r F 6878722181 r a F 6878722189 r 6895499397 a s F 6895499389 r 6912276596 a 6895499388 63607 a s a 6878722188 6895499396 a 6895499403 6912276611 a s 6912276603 63606"
  "a 6929053820 s a s"
private theorem mesh90to90LowPart388_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart388 ⟨⟨315/1024,637/2048⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart389 : Tree := centroidTree%
  "63600 63591 a 63599 63590 a s 63582 63574 a 6962608219 s a 6962608236 6979385435 a s"
private theorem mesh90to90LowPart389_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart389 ⟨⟨637/2048,161/512⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart387 : Tree := .split .a mesh90to90LowPart388 mesh90to90LowPart389
private theorem mesh90to90LowPart387_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart387 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart388_ok,mesh90to90LowPart389_ok⟩

private def mesh90to90LowPart381 : Tree := .split .s mesh90to90LowPart382 mesh90to90LowPart387
private theorem mesh90to90LowPart381_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart381 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart382_ok,mesh90to90LowPart387_ok⟩

private def mesh90to90LowPart367 : Tree := .split .a mesh90to90LowPart368 mesh90to90LowPart381
private theorem mesh90to90LowPart367_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart367 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart368_ok,mesh90to90LowPart381_ok⟩

private def mesh90to90LowPart391 : Tree := centroidTree%
  "F 6811613391 r F 6828390598 r a 6828390606 6828390597 a s 6845167806 6845167797 a 6845167805 6861945012 a s a 6828390605 6845167812 a 6845167822 s 6878722238 a s 6861945005 6878722212 a 6878722222 s"
  "6895499421 a 6895499437 6912276636 a s a F s"
private theorem mesh90to90LowPart391_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart391 ⟨⟨77/256,315/1024⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart392 : Tree := centroidTree%
  "6929053836 6962608251 a 6979385486 s 6979385450 6996162649 a 7029717100 s a F s"
private theorem mesh90to90LowPart392_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart392 ⟨⟨315/1024,161/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart390 : Tree := .split .a mesh90to90LowPart391 mesh90to90LowPart392
private theorem mesh90to90LowPart390_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart390 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart391_ok,mesh90to90LowPart392_ok⟩

private def mesh90to90LowPart366 : Tree := .split .s mesh90to90LowPart367 mesh90to90LowPart390
private theorem mesh90to90LowPart366_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart366 ⟨⟨77/256,161/512⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart367_ok,mesh90to90LowPart390_ok⟩

private def mesh90to90LowPart396 : Tree := centroidTree%
  "63569 63560 a 63568 63559 a s 63552 63543 a 63553 s a 63567 63558 a 63566 63557 a s 63552 a s 63536 63519 a 63534 63517 a s a"
private theorem mesh90to90LowPart396_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart396 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨127/128,509/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart397 : Tree := centroidTree%
  "6996162635 63550 a 63565 63548 a s 63532 63515 a 7113603115 s a"
private theorem mesh90to90LowPart397_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart397 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨509/512,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart395 : Tree := .split .s mesh90to90LowPart396 mesh90to90LowPart397
private theorem mesh90to90LowPart395_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart395 ⟨⟨161/512,329/1024⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart396_ok,mesh90to90LowPart397_ok⟩

private def mesh90to90LowPart398 : Tree := centroidTree%
  "63502 63484 a 63500 63482 a s 63467 63449 a 63469 s a 7214266378 63467 a s"
private theorem mesh90to90LowPart398_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart398 ⟨⟨329/1024,21/64⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart394 : Tree := .split .a mesh90to90LowPart395 mesh90to90LowPart398
private theorem mesh90to90LowPart394_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart394 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨127/128,255/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart395_ok,mesh90to90LowPart398_ok⟩

private def mesh90to90LowPart399 : Tree := centroidTree%
  "7096825931 7180711977 a F s F a"
private theorem mesh90to90LowPart399_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart399 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨255/256,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart393 : Tree := .split .s mesh90to90LowPart394 mesh90to90LowPart399
private theorem mesh90to90LowPart393_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart393 ⟨⟨161/512,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart394_ok,mesh90to90LowPart399_ok⟩

private def mesh90to90LowPart365 : Tree := .split .a mesh90to90LowPart366 mesh90to90LowPart393
private theorem mesh90to90LowPart365_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart365 ⟨⟨77/256,21/64⟩,⟨1/8,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart366_ok,mesh90to90LowPart393_ok⟩

private def mesh90to90LowPart363 : Tree := .split .r mesh90to90LowPart364 mesh90to90LowPart365
private theorem mesh90to90LowPart363_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart363 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart364_ok,mesh90to90LowPart365_ok⟩

private def mesh90to90LowPart269 : Tree := .split .s mesh90to90LowPart270 mesh90to90LowPart363
private theorem mesh90to90LowPart269_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart269 ⟨⟨77/256,21/64⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart270_ok,mesh90to90LowPart363_ok⟩

private def mesh90to90LowPart400 : Tree := centroidTree%
  "7449147679"
private theorem mesh90to90LowPart400_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart400 ⟨⟨77/256,21/64⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart268 : Tree := .split .r mesh90to90LowPart269 mesh90to90LowPart400
private theorem mesh90to90LowPart268_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart268 ⟨⟨77/256,21/64⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart269_ok,mesh90to90LowPart400_ok⟩

private def mesh90to90LowPart401 : Tree := centroidTree%
  "F"
private theorem mesh90to90LowPart401_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart401 ⟨⟨77/256,21/64⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart267 : Tree := .split .r mesh90to90LowPart268 mesh90to90LowPart401
private theorem mesh90to90LowPart267_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart267 ⟨⟨77/256,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart268_ok,mesh90to90LowPart401_ok⟩

private def mesh90to90LowPart247 : Tree := .split .a mesh90to90LowPart248 mesh90to90LowPart267
private theorem mesh90to90LowPart247_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart247 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart248_ok,mesh90to90LowPart267_ok⟩

private def mesh90to90LowPart155 : Tree := .split .s mesh90to90LowPart156 mesh90to90LowPart247
private theorem mesh90to90LowPart155_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart155 ⟨⟨35/128,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart156_ok,mesh90to90LowPart247_ok⟩

private def mesh90to90LowPart153 : Tree := .split .a mesh90to90LowPart154 mesh90to90LowPart155
private theorem mesh90to90LowPart153_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart153 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart154_ok,mesh90to90LowPart155_ok⟩

private def mesh90to90LowPart151 : Tree := .split .s mesh90to90LowPart152 mesh90to90LowPart153
private theorem mesh90to90LowPart151_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart151 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart152_ok,mesh90to90LowPart153_ok⟩

private def mesh90to90LowPart407 : Tree := centroidTree%
  "6643841108 6694172740 s"
private theorem mesh90to90LowPart407_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart407 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart409 : Tree := centroidTree%
  "6694172623 6677395381 6727726961 a s"
private theorem mesh90to90LowPart409_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart409 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart411 : Tree := centroidTree%
  "6744504236"
private theorem mesh90to90LowPart411_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart411 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart413 : Tree := centroidTree%
  "6744504168 6744504155 6778058552 a s 33613602 r"
private theorem mesh90to90LowPart413_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart413 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart415 : Tree := centroidTree%
  "6761281366 6778058577 6794835791 s 6778058577 6794835791 s r s 33613433 r"
private theorem mesh90to90LowPart415_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart415 ⟨⟨357/1024,721/2048⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart417 : Tree := centroidTree%
  "6778058547 6794835761 s 6778058547 6794835761 s r 33613433 r"
private theorem mesh90to90LowPart417_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart417 ⟨⟨721/2048,91/256⟩,⟨0,1⟩,⟨243/256,487/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart418 : Tree := centroidTree%
  "6794835754 3 6794835752 63272 63264 a s r s 6794835754 6811612968 s r 33613348 r 3 6794835737 63257 63249 a s r 63258 s 6794835737 6811612952 s 62777 r 63258 s r"
  "33613348 r a"
private theorem mesh90to90LowPart418_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart418 ⟨⟨721/2048,91/256⟩,⟨0,1⟩,⟨487/512,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart416 : Tree := .split .s mesh90to90LowPart417 mesh90to90LowPart418
private theorem mesh90to90LowPart416_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart416 ⟨⟨721/2048,91/256⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart417_ok,mesh90to90LowPart418_ok⟩

private def mesh90to90LowPart414 : Tree := .split .a mesh90to90LowPart415 mesh90to90LowPart416
private theorem mesh90to90LowPart414_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart414 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart415_ok,mesh90to90LowPart416_ok⟩

private def mesh90to90LowPart412 : Tree := .split .s mesh90to90LowPart413 mesh90to90LowPart414
private theorem mesh90to90LowPart412_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart412 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart413_ok,mesh90to90LowPart414_ok⟩

private def mesh90to90LowPart410 : Tree := .split .a mesh90to90LowPart411 mesh90to90LowPart412
private theorem mesh90to90LowPart410_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart410 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart411_ok,mesh90to90LowPart412_ok⟩

private def mesh90to90LowPart408 : Tree := .split .s mesh90to90LowPart409 mesh90to90LowPart410
private theorem mesh90to90LowPart408_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart408 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart409_ok,mesh90to90LowPart410_ok⟩

private def mesh90to90LowPart406 : Tree := .split .a mesh90to90LowPart407 mesh90to90LowPart408
private theorem mesh90to90LowPart406_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart406 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart407_ok,mesh90to90LowPart408_ok⟩

private def mesh90to90LowPart422 : Tree := centroidTree%
  "6744504118 6761281256 6794835683 s 33613938 r 6778058432 6794835643 63165 s 6794835643 63165 6811612857 r s r s 33613938 r 6794835631 63150 s 33613938 r a a a"
private theorem mesh90to90LowPart422_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart422 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart424 : Tree := centroidTree%
  "6761281315 6778058497 6778058492 6794835705 s 6778058492 6794835705 s r s 33613770 r a"
private theorem mesh90to90LowPart424_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart424 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart426 : Tree := centroidTree%
  "6794835673 63192 63192 63094 r 63190 s r s 33613770 r 6794835656 63177 s 6794835656 63177 s r 63175 s 33613770 r a"
private theorem mesh90to90LowPart426_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart426 ⟨⟨371/1024,749/2048⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart427 : Tree := centroidTree%
  "63162 63145 a 63160 63142 a s 63162 63145 a 63160 63142 a s r 63157 63140 a 63155 63137 a s 63157 63140 a 63155 63137 a s r s 33613770"
  "r"
private theorem mesh90to90LowPart427_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart427 ⟨⟨749/2048,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart425 : Tree := .split .a mesh90to90LowPart426 mesh90to90LowPart427
private theorem mesh90to90LowPart425_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart425 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart426_ok,mesh90to90LowPart427_ok⟩

private def mesh90to90LowPart423 : Tree := .split .a mesh90to90LowPart424 mesh90to90LowPart425
private theorem mesh90to90LowPart423_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart423 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart424_ok,mesh90to90LowPart425_ok⟩

private def mesh90to90LowPart421 : Tree := .split .s mesh90to90LowPart422 mesh90to90LowPart423
private theorem mesh90to90LowPart421_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart421 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart422_ok,mesh90to90LowPart423_ok⟩

private def mesh90to90LowPart431 : Tree := centroidTree%
  "63137 63120 a 63135 63117 a s 63137 63120 a 63135 63117 a s r 63132 63114 a 63130 63112 a s 63132 63114 a 63130 63112 a s r s 33613938"
  "r"
private theorem mesh90to90LowPart431_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart431 ⟨⟨189/512,763/2048⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart432 : Tree := centroidTree%
  "63102 63084 a 63099 63082 a s 63102 63084 a 63099 63082 a s r 63097 63079 a 63094 63077 a s 63097 63079 a 63094 63077 a s r s 33613938"
  "r"
private theorem mesh90to90LowPart432_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart432 ⟨⟨763/2048,385/1024⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart430 : Tree := .split .a mesh90to90LowPart431 mesh90to90LowPart432
private theorem mesh90to90LowPart430_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart430 ⟨⟨189/512,385/1024⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart431_ok,mesh90to90LowPart432_ok⟩

private def mesh90to90LowPart433 : Tree := centroidTree%
  "63071 63036 a 63066 63031 a s 33613938 r"
private theorem mesh90to90LowPart433_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart433 ⟨⟨385/1024,49/128⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart429 : Tree := .split .a mesh90to90LowPart430 mesh90to90LowPart433
private theorem mesh90to90LowPart429_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart429 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨15/16,241/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart430_ok,mesh90to90LowPart433_ok⟩

private def mesh90to90LowPart434 : Tree := centroidTree%
  "63127 63109 a 63125 63107 a s 63127 63109 a 63125 63107 a s r 63122 63104 a 63124 s 63122 63104 a 63124 s r s 33613770 r 63097 33613770 r"
  "a 63061 63026 a 63056 63020 a s 33613770 r a"
private theorem mesh90to90LowPart434_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart434 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨241/256,121/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart428 : Tree := .split .s mesh90to90LowPart429 mesh90to90LowPart434
private theorem mesh90to90LowPart428_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart428 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart429_ok,mesh90to90LowPart434_ok⟩

private def mesh90to90LowPart420 : Tree := .split .a mesh90to90LowPart421 mesh90to90LowPart428
private theorem mesh90to90LowPart420_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart420 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨15/16,121/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart421_ok,mesh90to90LowPart428_ok⟩

private def mesh90to90LowPart440 : Tree := centroidTree%
  "6794835738 6794835699 3 6794835696 63219 s r s 63205 a a 6794835729 6794835711 3 63231 63222 a 63232 s r s a 63218 63200 a 63215 63198 a s a s"
private theorem mesh90to90LowPart440_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart440 ⟨⟨91/256,371/1024⟩,⟨0,1/4⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart441 : Tree := centroidTree%
  "6778058522 6794835736 s 6794835699 6794835696 63219 s s 63205 a a 6794835729 6794835711 63231 63222 a 63232 s s a 63218 63200 a 63215 63198 a s a s 6845167395 r 63015"
  "r"
private theorem mesh90to90LowPart441_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart441 ⟨⟨91/256,371/1024⟩,⟨1/4,1/2⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart439 : Tree := .split .r mesh90to90LowPart440 mesh90to90LowPart441
private theorem mesh90to90LowPart439_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart439 ⟨⟨91/256,371/1024⟩,⟨0,1/2⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart440_ok,mesh90to90LowPart441_ok⟩

private def mesh90to90LowPart442 : Tree := centroidTree%
  "33613602"
private theorem mesh90to90LowPart442_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart442 ⟨⟨91/256,371/1024⟩,⟨1/2,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart438 : Tree := .split .r mesh90to90LowPart439 mesh90to90LowPart442
private theorem mesh90to90LowPart438_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart438 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart439_ok,mesh90to90LowPart442_ok⟩

private def mesh90to90LowPart444 : Tree := centroidTree%
  "63187 63170 a 63185 63167 a s 63187 63170 a 63185 63167 a s r 63183 63165 a 63180 63163 a s 63183 63165 a 63180 63163 a s r s 33613602"
  "r"
private theorem mesh90to90LowPart444_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart444 ⟨⟨371/1024,749/2048⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart445 : Tree := centroidTree%
  "63152 63135 a 63150 63132 a s 63152 63135 a 63150 63132 a s r 63147 63130 a 63150 s 63147 63130 a 63150 s r s 33613602 r"
private theorem mesh90to90LowPart445_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart445 ⟨⟨749/2048,189/512⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart443 : Tree := .split .a mesh90to90LowPart444 mesh90to90LowPart445
private theorem mesh90to90LowPart443_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart443 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart444_ok,mesh90to90LowPart445_ok⟩

private def mesh90to90LowPart437 : Tree := .split .a mesh90to90LowPart438 mesh90to90LowPart443
private theorem mesh90to90LowPart437_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart437 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨121/128,243/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart438_ok,mesh90to90LowPart443_ok⟩

private def mesh90to90LowPart448 : Tree := centroidTree%
  "3 6794835724 63244 63236 a s r 63246 s 6794835724 63244 63236 a s 62856 r 63243 63235 a 63244 s 62816 r s r 63243 s 33613433 r 63230 33613433 r"
  "a"
private theorem mesh90to90LowPart448_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart448 ⟨⟨91/256,735/2048⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart449 : Tree := centroidTree%
  "63213 63195 a 63211 63193 a s 63213 63195 a 63211 63193 a s r 63208 63191 a 63206 63188 a s 63208 63191 a 6912276198 s r s 33613433 r"
private theorem mesh90to90LowPart449_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart449 ⟨⟨735/2048,371/1024⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart447 : Tree := .split .a mesh90to90LowPart448 mesh90to90LowPart449
private theorem mesh90to90LowPart447_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart447 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart448_ok,mesh90to90LowPart449_ok⟩

private def mesh90to90LowPart450 : Tree := centroidTree%
  "63178 63160 a 63175 63158 a s 63178 63160 a 63175 63158 a s r 63178 6979385030 r s 33613433 r 63147 a"
private theorem mesh90to90LowPart450_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart450 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart446 : Tree := .split .a mesh90to90LowPart447 mesh90to90LowPart450
private theorem mesh90to90LowPart446_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart446 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨243/256,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart447_ok,mesh90to90LowPart450_ok⟩

private def mesh90to90LowPart436 : Tree := .split .s mesh90to90LowPart437 mesh90to90LowPart446
private theorem mesh90to90LowPart436_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart436 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart437_ok,mesh90to90LowPart446_ok⟩

private def mesh90to90LowPart451 : Tree := centroidTree%
  "63122 63086 a 63117 63081 a s 63112 63076 a 63107 63071 a s s 33613602 r 63051 63015 a 63046 63010 a s 33613602 r 63041 63005 a 63035 63000 a"
  "s 33613433 r s a"
private theorem mesh90to90LowPart451_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart451 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart435 : Tree := .split .a mesh90to90LowPart436 mesh90to90LowPart451
private theorem mesh90to90LowPart435_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart435 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨121/128,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart436_ok,mesh90to90LowPart451_ok⟩

private def mesh90to90LowPart419 : Tree := .split .s mesh90to90LowPart420 mesh90to90LowPart435
private theorem mesh90to90LowPart419_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart419 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart420_ok,mesh90to90LowPart435_ok⟩

private def mesh90to90LowPart405 : Tree := .split .a mesh90to90LowPart406 mesh90to90LowPart419
private theorem mesh90to90LowPart405_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart405 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart406_ok,mesh90to90LowPart419_ok⟩

private def mesh90to90LowPart455 : Tree := centroidTree%
  "6677395491 6727727071 a 6710949915 6744504279 6744504266 6778058663 a s 33613094 r a s"
private theorem mesh90to90LowPart455_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart455 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart458 : Tree := centroidTree%
  "6761281426 6778058608 6778058603 6778058596 6794835795 a s 6794835819 r s 33613263 r a"
private theorem mesh90to90LowPart458_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart458 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart462 : Tree := centroidTree%
  "6794835784 6794835767 3 63286 63278 a 63285 63277 a s r s a 3 63271 63263 a 63272 s r 63271 s 63256 a a"
private theorem mesh90to90LowPart462_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart462 ⟨⟨357/1024,91/256⟩,⟨0,1/4⟩,⟨61/64,489/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart463 : Tree := centroidTree%
  "3 6794835780 63300 63292 a s r 3 63299 63291 a 63298 63289 a s r s 63286 a 63269 63251 a 63267 63249 a s a"
private theorem mesh90to90LowPart463_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart463 ⟨⟨357/1024,91/256⟩,⟨0,1/4⟩,⟨489/512,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart461 : Tree := .split .s mesh90to90LowPart462 mesh90to90LowPart463
private theorem mesh90to90LowPart461_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart461 ⟨⟨357/1024,91/256⟩,⟨0,1/4⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart462_ok,mesh90to90LowPart463_ok⟩

private def mesh90to90LowPart464 : Tree := centroidTree%
  "6778058568 6794835767 a 6811613003 s 6845167432 s 6845167402 6878721829 s a"
private theorem mesh90to90LowPart464_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart464 ⟨⟨357/1024,91/256⟩,⟨1/4,1/2⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart460 : Tree := .split .r mesh90to90LowPart461 mesh90to90LowPart464
private theorem mesh90to90LowPart460_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart460 ⟨⟨357/1024,91/256⟩,⟨0,1/2⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart461_ok,mesh90to90LowPart464_ok⟩

private def mesh90to90LowPart465 : Tree := centroidTree%
  "33613263"
private theorem mesh90to90LowPart465_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart465 ⟨⟨357/1024,91/256⟩,⟨1/2,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart459 : Tree := .split .r mesh90to90LowPart460 mesh90to90LowPart465
private theorem mesh90to90LowPart459_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart459 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart460_ok,mesh90to90LowPart465_ok⟩

private def mesh90to90LowPart457 : Tree := .split .a mesh90to90LowPart458 mesh90to90LowPart459
private theorem mesh90to90LowPart457_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart457 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart458_ok,mesh90to90LowPart459_ok⟩

private def mesh90to90LowPart470 : Tree := centroidTree%
  "6778058633 6761281411 6794835825 a s 6794835810 3 63330 63321 a 63329 63320 a s r s 3 6794835793 63313 63305 a s r 3 63312 63303 a 63313 s r s a"
  "a"
private theorem mesh90to90LowPart470_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart470 ⟨⟨175/512,357/1024⟩,⟨0,1/4⟩,⟨245/256,491/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart471 : Tree := centroidTree%
  "6794835840 6794835823 3 63343 63334 a 63341 63333 a s r s a 3 63327 63319 a 63326 63318 a s r 3 63325 63316 a 63326 s r s 63312 a"
  "a"
private theorem mesh90to90LowPart471_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart471 ⟨⟨175/512,357/1024⟩,⟨0,1/4⟩,⟨491/512,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart469 : Tree := .split .s mesh90to90LowPart470 mesh90to90LowPart471
private theorem mesh90to90LowPart469_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart469 ⟨⟨175/512,357/1024⟩,⟨0,1/4⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart470_ok,mesh90to90LowPart471_ok⟩

private def mesh90to90LowPart472 : Tree := centroidTree%
  "6794835849 6828390247 a 6845167502 s"
private theorem mesh90to90LowPart472_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart472 ⟨⟨175/512,357/1024⟩,⟨1/4,1/2⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart468 : Tree := .split .r mesh90to90LowPart469 mesh90to90LowPart472
private theorem mesh90to90LowPart468_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart468 ⟨⟨175/512,357/1024⟩,⟨0,1/2⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart469_ok,mesh90to90LowPart472_ok⟩

private def mesh90to90LowPart473 : Tree := centroidTree%
  "33613094"
private theorem mesh90to90LowPart473_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart473 ⟨⟨175/512,357/1024⟩,⟨1/2,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart467 : Tree := .split .r mesh90to90LowPart468 mesh90to90LowPart473
private theorem mesh90to90LowPart467_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart467 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart468_ok,mesh90to90LowPart473_ok⟩

private def mesh90to90LowPart474 : Tree := centroidTree%
  "63299 63282 a 63297 63279 a s 63295 63277 a 63292 63275 a s s 6912276292 r 63264 63247 a 63262 63244 a s 6912276257 r 63260 63242 a 63257 63240 a"
  "s 6945830684 r s a 33613094 r"
private theorem mesh90to90LowPart474_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart474 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart466 : Tree := .split .a mesh90to90LowPart467 mesh90to90LowPart474
private theorem mesh90to90LowPart466_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart466 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart467_ok,mesh90to90LowPart474_ok⟩

private def mesh90to90LowPart456 : Tree := .split .s mesh90to90LowPart457 mesh90to90LowPart466
private theorem mesh90to90LowPart456_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart456 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart457_ok,mesh90to90LowPart466_ok⟩

private def mesh90to90LowPart454 : Tree := .split .a mesh90to90LowPart455 mesh90to90LowPart456
private theorem mesh90to90LowPart454_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart454 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart455_ok,mesh90to90LowPart456_ok⟩

private def mesh90to90LowPart478 : Tree := centroidTree%
  "6761281554"
private theorem mesh90to90LowPart478_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart478 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart481 : Tree := centroidTree%
  "6761281478 6778058689 6778058683 6794835881 a s 6794835905 r s"
private theorem mesh90to90LowPart481_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart481 ⟨⟨343/1024,693/2048⟩,⟨0,1/2⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart482 : Tree := centroidTree%
  "6778058659 6794835868 6794835851 a s 6794835875 r 6794835866 3 63386 63377 a 63385 63376 a s r s 3 63371 63362 a 63370 63361 a s r 3 63369 63360 a 63367"
  "63359 a s r s a 6828390303 r s"
private theorem mesh90to90LowPart482_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart482 ⟨⟨693/2048,175/512⟩,⟨0,1/2⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart480 : Tree := .split .a mesh90to90LowPart481 mesh90to90LowPart482
private theorem mesh90to90LowPart480_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart480 ⟨⟨343/1024,175/512⟩,⟨0,1/2⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart481_ok,mesh90to90LowPart482_ok⟩

private def mesh90to90LowPart483 : Tree := centroidTree%
  "33612923"
private theorem mesh90to90LowPart483_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart483 ⟨⟨343/1024,175/512⟩,⟨1/2,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart479 : Tree := .split .r mesh90to90LowPart480 mesh90to90LowPart483
private theorem mesh90to90LowPart479_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart479 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart480_ok,mesh90to90LowPart483_ok⟩

private def mesh90to90LowPart477 : Tree := .split .a mesh90to90LowPart478 mesh90to90LowPart479
private theorem mesh90to90LowPart477_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart477 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart478_ok,mesh90to90LowPart479_ok⟩

private def mesh90to90LowPart485 : Tree := centroidTree%
  "6744504322 6778058719 a 6778058750 6778058711 6794835910 a 6794835925 6794835908 a s 6794835931 r a s 33612753 r"
private theorem mesh90to90LowPart485_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart485 ⟨⟨21/64,343/1024⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart490 : Tree := centroidTree%
  "6794835897 3 6794835879 63400 63391 a s r F 63399 63390 a 63398 63389 a s r s a"
private theorem mesh90to90LowPart490_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart490 ⟨⟨343/1024,693/2048⟩,⟨0,1/4⟩,⟨247/256,495/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart491 : Tree := centroidTree%
  "3 63384 63375 a 63383 63374 a s r F 63382 63373 a 63380 63372 a s r s F 63366 63358 a 63365 63357 a s r 63366 s a"
private theorem mesh90to90LowPart491_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart491 ⟨⟨693/2048,175/512⟩,⟨0,1/4⟩,⟨247/256,495/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart489 : Tree := .split .a mesh90to90LowPart490 mesh90to90LowPart491
private theorem mesh90to90LowPart489_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart489 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨247/256,495/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart490_ok,mesh90to90LowPart491_ok⟩

private def mesh90to90LowPart493 : Tree := centroidTree%
  "F 6794835892 63413 63404 a s r F 63412 63403 a 63411 63402 a s r s F 63397 63388 a 63396 63387 a s r F 63395 63386 a 63394 63385"
  "a s r s a"
private theorem mesh90to90LowPart493_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart493 ⟨⟨343/1024,693/2048⟩,⟨0,1/4⟩,⟨495/512,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart494 : Tree := centroidTree%
  "F 63379 63371 a 63380 s r 63379 s 63364 a"
private theorem mesh90to90LowPart494_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart494 ⟨⟨693/2048,175/512⟩,⟨0,1/4⟩,⟨495/512,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart492 : Tree := .split .a mesh90to90LowPart493 mesh90to90LowPart494
private theorem mesh90to90LowPart492_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart492 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨495/512,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart493_ok,mesh90to90LowPart494_ok⟩

private def mesh90to90LowPart488 : Tree := .split .s mesh90to90LowPart489 mesh90to90LowPart492
private theorem mesh90to90LowPart488_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart488 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart489_ok,mesh90to90LowPart492_ok⟩

private def mesh90to90LowPart495 : Tree := centroidTree%
  "6878721990"
private theorem mesh90to90LowPart495_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart495 ⟨⟨343/1024,175/512⟩,⟨1/4,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart487 : Tree := .split .r mesh90to90LowPart488 mesh90to90LowPart495
private theorem mesh90to90LowPart487_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart487 ⟨⟨343/1024,175/512⟩,⟨0,1/2⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart488_ok,mesh90to90LowPart495_ok⟩

private def mesh90to90LowPart496 : Tree := centroidTree%
  "33612753"
private theorem mesh90to90LowPart496_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart496 ⟨⟨343/1024,175/512⟩,⟨1/2,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart486 : Tree := .split .r mesh90to90LowPart487 mesh90to90LowPart496
private theorem mesh90to90LowPart486_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart486 ⟨⟨343/1024,175/512⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart487_ok,mesh90to90LowPart496_ok⟩

private def mesh90to90LowPart484 : Tree := .split .a mesh90to90LowPart485 mesh90to90LowPart486
private theorem mesh90to90LowPart484_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart484 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart485_ok,mesh90to90LowPart486_ok⟩

private def mesh90to90LowPart476 : Tree := .split .s mesh90to90LowPart477 mesh90to90LowPart484
private theorem mesh90to90LowPart476_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart476 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart477_ok,mesh90to90LowPart484_ok⟩

private def mesh90to90LowPart503 : Tree := centroidTree%
  "3 6794835836 63357 63348 a s r 3 63356 63347 a 63354 63346 a s r s 3 63353 63345 a 63352 63343 a s r 63353 s s"
private theorem mesh90to90LowPart503_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart503 ⟨⟨175/512,1407/4096⟩,⟨0,1/4⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart504 : Tree := centroidTree%
  "3 63340 63332 a 63339 63330 a s r 3 63340 63339 s r s 63338 s"
private theorem mesh90to90LowPart504_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart504 ⟨⟨1407/4096,707/2048⟩,⟨0,1/4⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart502 : Tree := .split .a mesh90to90LowPart503 mesh90to90LowPart504
private theorem mesh90to90LowPart502_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart502 ⟨⟨175/512,707/2048⟩,⟨0,1/4⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart503_ok,mesh90to90LowPart504_ok⟩

private def mesh90to90LowPart505 : Tree := centroidTree%
  "63325 63308 a 63323 63305 a s 63321 63303 a 63318 63301 a s s"
private theorem mesh90to90LowPart505_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart505 ⟨⟨707/2048,357/1024⟩,⟨0,1/4⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart501 : Tree := .split .a mesh90to90LowPart502 mesh90to90LowPart505
private theorem mesh90to90LowPart501_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart501 ⟨⟨175/512,357/1024⟩,⟨0,1/4⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart502_ok,mesh90to90LowPart505_ok⟩

private def mesh90to90LowPart506 : Tree := centroidTree%
  "6912276361"
private theorem mesh90to90LowPart506_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart506 ⟨⟨175/512,357/1024⟩,⟨1/4,1/2⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart500 : Tree := .split .r mesh90to90LowPart501 mesh90to90LowPart506
private theorem mesh90to90LowPart500_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart500 ⟨⟨175/512,357/1024⟩,⟨0,1/2⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart501_ok,mesh90to90LowPart506_ok⟩

private def mesh90to90LowPart507 : Tree := centroidTree%
  "33612923"
private theorem mesh90to90LowPart507_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart507 ⟨⟨175/512,357/1024⟩,⟨1/2,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart499 : Tree := .split .r mesh90to90LowPart500 mesh90to90LowPart507
private theorem mesh90to90LowPart499_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart499 ⟨⟨175/512,357/1024⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart500_ok,mesh90to90LowPart507_ok⟩

private def mesh90to90LowPart508 : Tree := centroidTree%
  "63290 63273 a 63288 63270 a s 6945830715 r 63286 63268 a 63283 63266 a s 6979385142 r s 33612923 r 63255 63237 a 63257 s 6996162328 r 63255 s 33612923 r"
  "a"
private theorem mesh90to90LowPart508_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart508 ⟨⟨357/1024,91/256⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart498 : Tree := .split .a mesh90to90LowPart499 mesh90to90LowPart508
private theorem mesh90to90LowPart498_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart498 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨123/128,247/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart499_ok,mesh90to90LowPart508_ok⟩

private def mesh90to90LowPart509 : Tree := centroidTree%
  "63351 63334 a 63349 63331 a s 63347 63329 a 63344 63327 a s s 63316 63299 a 63314 63296 a s 63312 63294 a 63309 63292 a s s a 63285"
  "63250 a 63281 63246 a s a 7147157394 r 33612753 r"
private theorem mesh90to90LowPart509_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart509 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨247/256,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart497 : Tree := .split .s mesh90to90LowPart498 mesh90to90LowPart509
private theorem mesh90to90LowPart497_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart497 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart498_ok,mesh90to90LowPart509_ok⟩

private def mesh90to90LowPart475 : Tree := .split .a mesh90to90LowPart476 mesh90to90LowPart497
private theorem mesh90to90LowPart475_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart475 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart476_ok,mesh90to90LowPart497_ok⟩

private def mesh90to90LowPart453 : Tree := .split .s mesh90to90LowPart454 mesh90to90LowPart475
private theorem mesh90to90LowPart453_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart453 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart454_ok,mesh90to90LowPart475_ok⟩

private def mesh90to90LowPart514 : Tree := centroidTree%
  "63239 63221 a 63236 63219 a s 6912276231 r 63234 63216 a 63231 63214 a s 6945830658 r s 33613263 r 63203 63186 a 63201 63183 a s 6945830628 r 63203 s"
  "33613263 r a"
private theorem mesh90to90LowPart514_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart514 ⟨⟨91/256,371/1024⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart515 : Tree := centroidTree%
  "63173 63137 a 63168 63132 a s 33613263 r"
private theorem mesh90to90LowPart515_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart515 ⟨⟨371/1024,189/512⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart513 : Tree := .split .a mesh90to90LowPart514 mesh90to90LowPart515
private theorem mesh90to90LowPart513_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart513 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨61/64,245/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart514_ok,mesh90to90LowPart515_ok⟩

private def mesh90to90LowPart516 : Tree := centroidTree%
  "63229 63211 a 63231 s 6979385086 r 63229 s 33613094 r 63198 a 63163 63127 a 63158 63123 a s 33613094 r a"
private theorem mesh90to90LowPart516_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart516 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨245/256,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart512 : Tree := .split .s mesh90to90LowPart513 mesh90to90LowPart516
private theorem mesh90to90LowPart512_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart512 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart513_ok,mesh90to90LowPart516_ok⟩

private def mesh90to90LowPart517 : Tree := centroidTree%
  "63102 63066 a 63097 63061 a s 33613263 r 63092 63056 a 63087 63051 a s 33613094 r s 63040 33613263 r 63030 s a"
private theorem mesh90to90LowPart517_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart517 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart511 : Tree := .split .a mesh90to90LowPart512 mesh90to90LowPart517
private theorem mesh90to90LowPart511_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart511 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨61/64,123/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart512_ok,mesh90to90LowPart517_ok⟩

private def mesh90to90LowPart519 : Tree := centroidTree%
  "63224 63189 a 63220 63184 a s 33612923 r 63215 63179 a 63210 63175 a s 33612753 r s 63153 63118 a 63148 63113 a s 33612923 r 63144 63108 a 63139"
  "63103 a s 33612753 r s a"
private theorem mesh90to90LowPart519_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart519 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart520 : Tree := centroidTree%
  "63091 33612923 r 63081 s 63020 a"
private theorem mesh90to90LowPart520_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart520 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart518 : Tree := .split .a mesh90to90LowPart519 mesh90to90LowPart520
private theorem mesh90to90LowPart518_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart518 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨123/128,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart519_ok,mesh90to90LowPart520_ok⟩

private def mesh90to90LowPart510 : Tree := .split .s mesh90to90LowPart511 mesh90to90LowPart518
private theorem mesh90to90LowPart510_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart510 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart511_ok,mesh90to90LowPart518_ok⟩

private def mesh90to90LowPart452 : Tree := .split .a mesh90to90LowPart453 mesh90to90LowPart510
private theorem mesh90to90LowPart452_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart452 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart453_ok,mesh90to90LowPart510_ok⟩

private def mesh90to90LowPart404 : Tree := .split .s mesh90to90LowPart405 mesh90to90LowPart452
private theorem mesh90to90LowPart404_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart404 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart405_ok,mesh90to90LowPart452_ok⟩

private def mesh90to90LowPart524 : Tree := centroidTree%
  "63001 62965 a 62995 62960 a s 33613938 r 62990 62954 a 62985 62949 a s 33613770 r s 62989 33613602 r 62979 s s 62929 62893 a 62934 s 33613938 r"
  "62928 s 62917 s a"
private theorem mesh90to90LowPart524_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart524 ⟨⟨49/128,203/512⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart525 : Tree := centroidTree%
  "62867 62795 a 62856 62784 a s 62845 62772 a 62834 62761 a s s"
private theorem mesh90to90LowPart525_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart525 ⟨⟨203/512,105/256⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart523 : Tree := .split .a mesh90to90LowPart524 mesh90to90LowPart525
private theorem mesh90to90LowPart523_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart523 ⟨⟨49/128,105/256⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart524_ok,mesh90to90LowPart525_ok⟩

private def mesh90to90LowPart526 : Tree := centroidTree%
  "62723 62649 a 62711 62637 a s 62720 s 62597 a"
private theorem mesh90to90LowPart526_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart526 ⟨⟨105/256,7/16⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart522 : Tree := .split .a mesh90to90LowPart523 mesh90to90LowPart526
private theorem mesh90to90LowPart522_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart522 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨15/16,61/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart523_ok,mesh90to90LowPart526_ok⟩

private def mesh90to90LowPart527 : Tree := centroidTree%
  "62968 62896 a 62958 62885 a s 62947 62874 a 62937 62863 a s s 62823 62750 a 62812 62738 a s 62821 s a 62697 62548 a 62674 62524 a s"
  "a"
private theorem mesh90to90LowPart527_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart527 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨61/64,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart521 : Tree := .split .s mesh90to90LowPart522 mesh90to90LowPart527
private theorem mesh90to90LowPart521_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart521 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart522_ok,mesh90to90LowPart527_ok⟩

private def mesh90to90LowPart403 : Tree := .split .a mesh90to90LowPart404 mesh90to90LowPart521
private theorem mesh90to90LowPart403_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart403 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart404_ok,mesh90to90LowPart521_ok⟩

private def mesh90to90LowPart538 : Tree := centroidTree%
  "6778058745 6778058739 6794835938 a s 6794835923 F 6794835918 63434 a 63441 63433 a s r s F 63427 63419 a 63426 63417 a s r F 63425 63416 a 63424 63415 a"
  "s r s a a"
private theorem mesh90to90LowPart538_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart538 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨31/32,497/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart540 : Tree := centroidTree%
  "6794835953 6794835934 F 6794835932 63455 6811613147 63454 s r s r s F 6794835925 63448 s r 63447 s a a"
private theorem mesh90to90LowPart540_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart540 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨497/512,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart541 : Tree := centroidTree%
  "F 63440 63432 a 63439 63431 a s r F 63438 63430 a 63437 63428 a s r s F 63423 63414 a 63422 63413 a s r F 63421 63412 a"
  "63420 63411 a s r s a"
private theorem mesh90to90LowPart541_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart541 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨497/512,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart539 : Tree := .split .a mesh90to90LowPart540 mesh90to90LowPart541
private theorem mesh90to90LowPart539_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart539 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨497/512,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart540_ok,mesh90to90LowPart541_ok⟩

private def mesh90to90LowPart537 : Tree := .split .s mesh90to90LowPart538 mesh90to90LowPart539
private theorem mesh90to90LowPart537_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart537 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart538_ok,mesh90to90LowPart539_ok⟩

private def mesh90to90LowPart543 : Tree := centroidTree%
  "F 63410 63401 a 63409 63400 a s r F 63408 63399 a 63407 63398 a s r s F 63406 63397 a 63407 s r 63406 s s F 63392 63384"
  "a 63391 63383 a s r 63392 s 63390 s a"
private theorem mesh90to90LowPart543_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart543 ⟨⟨343/1024,693/2048⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart544 : Tree := centroidTree%
  "63377 63360 a 63375 63358 a s 63373 63355 a 63371 63353 a s s"
private theorem mesh90to90LowPart544_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart544 ⟨⟨693/2048,175/512⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart542 : Tree := .split .a mesh90to90LowPart543 mesh90to90LowPart544
private theorem mesh90to90LowPart542_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart542 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart543_ok,mesh90to90LowPart544_ok⟩

private def mesh90to90LowPart536 : Tree := .split .a mesh90to90LowPart537 mesh90to90LowPart542
private theorem mesh90to90LowPart536_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart536 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨31/32,249/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart537_ok,mesh90to90LowPart542_ok⟩

private def mesh90to90LowPart548 : Tree := centroidTree%
  "6794835947 F 6811613161 63468 s r s F 6811613154 63461 s r 63460 s a F 63453 63445 a 63452 63444 a s r F 63451 63443 a 63450 63442 a s"
  "r s a"
private theorem mesh90to90LowPart548_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart548 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart549 : Tree := centroidTree%
  "F 63436 63427 a 63435 63426 a s r F 63434 63425 a 63433 63424 a s r s F 63419 63410 a 63420 s r 63419 s a"
private theorem mesh90to90LowPart549_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart549 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart547 : Tree := .split .a mesh90to90LowPart548 mesh90to90LowPart549
private theorem mesh90to90LowPart547_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart547 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨249/256,499/512⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart548_ok,mesh90to90LowPart549_ok⟩

private def mesh90to90LowPart551 : Tree := centroidTree%
  "F 63467 63458 a 63466 63457 a s r F 63465 63456 a 63463 63455 a s r s F 63449 63441 a 63448 63440 a s r F 63447 63438 a"
  "63446 63437 a s r s a"
private theorem mesh90to90LowPart551_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart551 ⟨⟨21/64,679/2048⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart552 : Tree := centroidTree%
  "F 63432 63423 a 63433 s r 63432 s 63417 a"
private theorem mesh90to90LowPart552_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart552 ⟨⟨679/2048,343/1024⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart550 : Tree := .split .a mesh90to90LowPart551 mesh90to90LowPart552
private theorem mesh90to90LowPart550_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart550 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨499/512,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart551_ok,mesh90to90LowPart552_ok⟩

private def mesh90to90LowPart546 : Tree := .split .s mesh90to90LowPart547 mesh90to90LowPart550
private theorem mesh90to90LowPart546_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart546 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart547_ok,mesh90to90LowPart550_ok⟩

private def mesh90to90LowPart553 : Tree := centroidTree%
  "63403 63386 a 63401 63384 a s 63399 63382 a 63397 63380 a s s 63368 63351 a 63366 63349 a s 63364 63347 a 63362 63344 a s s a"
private theorem mesh90to90LowPart553_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart553 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart545 : Tree := .split .a mesh90to90LowPart546 mesh90to90LowPart553
private theorem mesh90to90LowPart545_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart545 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨249/256,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart546_ok,mesh90to90LowPart553_ok⟩

private def mesh90to90LowPart535 : Tree := .split .s mesh90to90LowPart536 mesh90to90LowPart545
private theorem mesh90to90LowPart535_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart535 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart536_ok,mesh90to90LowPart545_ok⟩

private def mesh90to90LowPart554 : Tree := centroidTree%
  "7046494226"
private theorem mesh90to90LowPart554_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart554 ⟨⟨21/64,175/512⟩,⟨1/4,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart534 : Tree := .split .r mesh90to90LowPart535 mesh90to90LowPart554
private theorem mesh90to90LowPart534_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart534 ⟨⟨21/64,175/512⟩,⟨0,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart535_ok,mesh90to90LowPart554_ok⟩

private def mesh90to90LowPart555 : Tree := centroidTree%
  "33612581"
private theorem mesh90to90LowPart555_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart555 ⟨⟨21/64,175/512⟩,⟨1/2,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart533 : Tree := .split .r mesh90to90LowPart534 mesh90to90LowPart555
private theorem mesh90to90LowPart533_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart533 ⟨⟨21/64,175/512⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart534_ok,mesh90to90LowPart555_ok⟩

private def mesh90to90LowPart558 : Tree := centroidTree%
  "63342 63325 a 63340 63322 a s 6979385199 r 63338 63320 a 63336 63318 a s 7029716842 r s 63338 7080048486 r 63333 s s 63312 63309 s 7046494028 r 63307 s"
  "63303 s a"
private theorem mesh90to90LowPart558_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart558 ⟨⟨175/512,357/1024⟩,⟨0,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart559 : Tree := centroidTree%
  "63276 63241 a 63272 63236 a s 63267 63232 a 63263 63227 a s s"
private theorem mesh90to90LowPart559_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart559 ⟨⟨357/1024,91/256⟩,⟨0,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart557 : Tree := .split .a mesh90to90LowPart558 mesh90to90LowPart559
private theorem mesh90to90LowPart557_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart557 ⟨⟨175/512,91/256⟩,⟨0,1/2⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart558_ok,mesh90to90LowPart559_ok⟩

private def mesh90to90LowPart560 : Tree := centroidTree%
  "33612581"
private theorem mesh90to90LowPart560_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart560 ⟨⟨175/512,91/256⟩,⟨1/2,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart556 : Tree := .split .r mesh90to90LowPart557 mesh90to90LowPart560
private theorem mesh90to90LowPart556_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart556 ⟨⟨175/512,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart557_ok,mesh90to90LowPart560_ok⟩

private def mesh90to90LowPart532 : Tree := .split .a mesh90to90LowPart533 mesh90to90LowPart556
private theorem mesh90to90LowPart532_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart532 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,125/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart533_ok,mesh90to90LowPart556_ok⟩

private def mesh90to90LowPart566 : Tree := centroidTree%
  "F 63462 63454 a 63461 63453 a s r F 63460 63452 a 63459 63451 a s r s 63460 s 63447 63445 s 63443 s a 63430 63412 a 63428 63410"
  "a s 63426 63408 a 63423 63406 a s s a"
private theorem mesh90to90LowPart566_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart566 ⟨⟨21/64,343/1024⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart567 : Tree := centroidTree%
  "63395 63377 a 63393 63375 a s 63391 63373 a 63388 63371 a s s 63364 a"
private theorem mesh90to90LowPart567_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart567 ⟨⟨343/1024,175/512⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart565 : Tree := .split .a mesh90to90LowPart566 mesh90to90LowPart567
private theorem mesh90to90LowPart565_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart565 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨125/128,251/256⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart566_ok,mesh90to90LowPart567_ok⟩

private def mesh90to90LowPart568 : Tree := centroidTree%
  "63456 63439 a 63454 63437 a s 63452 63435 a 63450 63433 a s s 63421 63404 a 63419 63402 a s 63417 63400 a 63415 63397 a s s a 63391"
  "63355 a 63386 63351 a s a"
private theorem mesh90to90LowPart568_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart568 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨251/256,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart564 : Tree := .split .s mesh90to90LowPart565 mesh90to90LowPart568
private theorem mesh90to90LowPart564_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart564 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart565_ok,mesh90to90LowPart568_ok⟩

private def mesh90to90LowPart569 : Tree := centroidTree%
  "63329 63294 a 63325 63289 a s 63320 63285 a 63316 63280 a s s 63258 63222 a 63254 63218 a s 63249 63213 a 63254 s s a"
private theorem mesh90to90LowPart569_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart569 ⟨⟨175/512,91/256⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart563 : Tree := .split .a mesh90to90LowPart564 mesh90to90LowPart569
private theorem mesh90to90LowPart563_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart563 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart564_ok,mesh90to90LowPart569_ok⟩

private def mesh90to90LowPart570 : Tree := centroidTree%
  "7818246179"
private theorem mesh90to90LowPart570_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart570 ⟨⟨21/64,91/256⟩,⟨1/4,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart562 : Tree := .split .r mesh90to90LowPart563 mesh90to90LowPart570
private theorem mesh90to90LowPart562_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart562 ⟨⟨21/64,91/256⟩,⟨0,1/2⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart563_ok,mesh90to90LowPart570_ok⟩

private def mesh90to90LowPart571 : Tree := centroidTree%
  "33612237"
private theorem mesh90to90LowPart571_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart571 ⟨⟨21/64,91/256⟩,⟨1/2,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart561 : Tree := .split .r mesh90to90LowPart562 mesh90to90LowPart571
private theorem mesh90to90LowPart561_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart561 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨125/128,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart562_ok,mesh90to90LowPart571_ok⟩

private def mesh90to90LowPart531 : Tree := .split .s mesh90to90LowPart532 mesh90to90LowPart561
private theorem mesh90to90LowPart531_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart531 ⟨⟨21/64,91/256⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart532_ok,mesh90to90LowPart561_ok⟩

private def mesh90to90LowPart573 : Tree := centroidTree%
  "63205 63170 a 63201 63165 a s 33612581 r 63196 63160 a 63191 63155 a s 33612409 r s 63196 33612237 r 63187 33612064 r s s 63143 33612581 r 63134 s"
  "63124 s a"
private theorem mesh90to90LowPart573_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart573 ⟨⟨91/256,189/512⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart574 : Tree := centroidTree%
  "63071 62999 a 63062 62989 a s 63052 62979 a 63042 62968 a s s"
private theorem mesh90to90LowPart574_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart574 ⟨⟨189/512,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart572 : Tree := .split .a mesh90to90LowPart573 mesh90to90LowPart574
private theorem mesh90to90LowPart572_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart572 ⟨⟨91/256,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart573_ok,mesh90to90LowPart574_ok⟩

private def mesh90to90LowPart530 : Tree := .split .a mesh90to90LowPart531 mesh90to90LowPart572
private theorem mesh90to90LowPart530_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart530 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart531_ok,mesh90to90LowPart572_ok⟩

private def mesh90to90LowPart580 : Tree := centroidTree%
  "63448 63430 a 63446 63428 a s 63444 63426 a 63442 63424 a s s 63444 63440 s s 63417 63409 s a 63382 63347 a 63378 63342 a s 63374 63338"
  "a 63369 63334 a s s a"
private theorem mesh90to90LowPart580_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart580 ⟨⟨21/64,175/512⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart581 : Tree := centroidTree%
  "63311 63276 a 63307 63271 a s 63302 63267 a 63298 63262 a s s 63249 a"
private theorem mesh90to90LowPart581_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart581 ⟨⟨175/512,91/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart579 : Tree := .split .a mesh90to90LowPart580 mesh90to90LowPart581
private theorem mesh90to90LowPart579_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart579 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart580_ok,mesh90to90LowPart581_ok⟩

private def mesh90to90LowPart582 : Tree := centroidTree%
  "63436 63400 a 63432 63396 a s F s 63365 63329 a 63361 F a s F s a 63303 63231 a F s a"
private theorem mesh90to90LowPart582_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart582 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart578 : Tree := .split .s mesh90to90LowPart579 mesh90to90LowPart582
private theorem mesh90to90LowPart578_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart578 ⟨⟨21/64,91/256⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart579_ok,mesh90to90LowPart582_ok⟩

private def mesh90to90LowPart583 : Tree := centroidTree%
  "63177 63105 a 63168 63095 a s F s 63032 62958 a 63022 F a s F s a"
private theorem mesh90to90LowPart583_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart583 ⟨⟨91/256,49/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart577 : Tree := .split .a mesh90to90LowPart578 mesh90to90LowPart583
private theorem mesh90to90LowPart577_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart577 ⟨⟨21/64,49/128⟩,⟨0,1/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart578_ok,mesh90to90LowPart583_ok⟩

private def mesh90to90LowPart584 : Tree := centroidTree%
  "6509623378"
private theorem mesh90to90LowPart584_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart584 ⟨⟨21/64,49/128⟩,⟨1/4,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart576 : Tree := .split .r mesh90to90LowPart577 mesh90to90LowPart584
private theorem mesh90to90LowPart576_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart576 ⟨⟨21/64,49/128⟩,⟨0,1/2⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart577_ok,mesh90to90LowPart584_ok⟩

private def mesh90to90LowPart585 : Tree := centroidTree%
  "33611891"
private theorem mesh90to90LowPart585_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart585 ⟨⟨21/64,49/128⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart575 : Tree := .split .r mesh90to90LowPart576 mesh90to90LowPart585
private theorem mesh90to90LowPart575_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart575 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart576_ok,mesh90to90LowPart585_ok⟩

private def mesh90to90LowPart529 : Tree := .split .s mesh90to90LowPart530 mesh90to90LowPart575
private theorem mesh90to90LowPart529_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart529 ⟨⟨21/64,49/128⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart530_ok,mesh90to90LowPart575_ok⟩

private def mesh90to90LowPart586 : Tree := centroidTree%
  "62926 62852 a 62915 62842 a s 62905 62831 a 62915 s s 62904 62883 s s 62799 62755 s a 62650 62499 a 62627 62475 a s 62604 62450 a 62580"
  "62426 a s s a"
private theorem mesh90to90LowPart586_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart586 ⟨⟨49/128,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart528 : Tree := .split .a mesh90to90LowPart529 mesh90to90LowPart586
private theorem mesh90to90LowPart528_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart528 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart529_ok,mesh90to90LowPart586_ok⟩

private def mesh90to90LowPart402 : Tree := .split .s mesh90to90LowPart403 mesh90to90LowPart528
private theorem mesh90to90LowPart402_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart402 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart403_ok,mesh90to90LowPart528_ok⟩

private def mesh90to90LowPart150 : Tree := .split .a mesh90to90LowPart151 mesh90to90LowPart402
private theorem mesh90to90LowPart150_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart150 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart151_ok,mesh90to90LowPart402_ok⟩

private def mesh90to90LowPart10 : Tree := .split .s mesh90to90LowPart11 mesh90to90LowPart150
private theorem mesh90to90LowPart10_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart11_ok,mesh90to90LowPart150_ok⟩

private def mesh90to90LowPart8 : Tree := .split .a mesh90to90LowPart9 mesh90to90LowPart10
private theorem mesh90to90LowPart8_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart9_ok,mesh90to90LowPart10_ok⟩

private def mesh90to90LowPart6 : Tree := .split .s mesh90to90LowPart7 mesh90to90LowPart8
private theorem mesh90to90LowPart6_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart7_ok,mesh90to90LowPart8_ok⟩

private def mesh90to90LowPart591 : Tree := centroidTree%
  "60774"
private theorem mesh90to90LowPart591_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart591 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart594 : Tree := centroidTree%
  "61614"
private theorem mesh90to90LowPart594_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart594 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,27/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart596 : Tree := centroidTree%
  "62027 62231 62434 62434 62333 62384 62420 62384 a s s a a s 62231 62333 62310 a 62367 62296 a s s 62129 62231 62182 a s 62239 62167 a 62224"
  "62152 a s s a a s"
private theorem mesh90to90LowPart596_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart596 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart597 : Tree := centroidTree%
  "62027 62126 62055 a 62111 62039 a s 62095 62023 a 62103 s s s 61821 61924 61999 61927 a s s 62007 s a 61821 61896 s 61862 s 61786 a"
  "a"
private theorem mesh90to90LowPart597_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart597 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart595 : Tree := .split .a mesh90to90LowPart596 mesh90to90LowPart597
private theorem mesh90to90LowPart595_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart595 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨27/32,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart596_ok,mesh90to90LowPart597_ok⟩

private def mesh90to90LowPart593 : Tree := .split .s mesh90to90LowPart594 mesh90to90LowPart595
private theorem mesh90to90LowPart593_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart593 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart594_ok,mesh90to90LowPart595_ok⟩

private def mesh90to90LowPart598 : Tree := centroidTree%
  "61614 61642 61497 a 61606 61459 a s 61570 61422 a 61585 s s s 61197 61406 61389 61243 a s s 61403 s a 61197 61191 s 61109 s 60987 a"
  "a"
private theorem mesh90to90LowPart598_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart598 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart592 : Tree := .split .a mesh90to90LowPart593 mesh90to90LowPart598
private theorem mesh90to90LowPart592_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart592 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart593_ok,mesh90to90LowPart598_ok⟩

private def mesh90to90LowPart590 : Tree := .split .s mesh90to90LowPart591 mesh90to90LowPart592
private theorem mesh90to90LowPart590_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart590 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart591_ok,mesh90to90LowPart592_ok⟩

private def mesh90to90LowPart600 : Tree := centroidTree%
  "33614346 33614779 60774 60502 a s 60316 33614460 a 33614643 33614350 a s a s 33613907 33614286 33613998 a s 59858 s 33613907 33613834 s 33613708 s a a"
private theorem mesh90to90LowPart600_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart600 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,13/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart601 : Tree := centroidTree%
  "60697 60403 a 60604 33614737 a s 60624 s 60224 a 33614062 33613458 a 33613835 33613207 a s a"
private theorem mesh90to90LowPart601_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart601 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨13/16,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart599 : Tree := .split .s mesh90to90LowPart600 mesh90to90LowPart601
private theorem mesh90to90LowPart599_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart599 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart600_ok,mesh90to90LowPart601_ok⟩

private def mesh90to90LowPart589 : Tree := .split .a mesh90to90LowPart590 mesh90to90LowPart599
private theorem mesh90to90LowPart589_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart589 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart590_ok,mesh90to90LowPart599_ok⟩

private def mesh90to90LowPart612 : Tree := centroidTree%
  "62536 62485 62536 62512 a s a 62586 62599 62582 a 62596 62578 a s s 62561 62573 s 62569 s a 62541 62505 a 62534 62499 a s a s"
private theorem mesh90to90LowPart612_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart612 ⟨⟨7/16,231/512⟩,⟨0,1/4⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart613 : Tree := centroidTree%
  "62484 62448 a 62477 62441 a s 62470 62434 a 62463 62427 a s s 62413 62377 a 62417 s 62410 s a"
private theorem mesh90to90LowPart613_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart613 ⟨⟨231/512,119/256⟩,⟨0,1/4⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart611 : Tree := .split .a mesh90to90LowPart612 mesh90to90LowPart613
private theorem mesh90to90LowPart611_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart611 ⟨⟨7/16,119/256⟩,⟨0,1/4⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart612_ok,mesh90to90LowPart613_ok⟩

private def mesh90to90LowPart614 : Tree := centroidTree%
  "62598 62563 a 62592 62556 a s 62585 62550 a 62579 62543 a s s 62527 62492 a 62521 62485 a s 62514 62478 a 62518 s s a 62467 62396 a"
  "62454 62382 a s a"
private theorem mesh90to90LowPart614_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart614 ⟨⟨7/16,119/256⟩,⟨0,1/4⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart610 : Tree := .split .s mesh90to90LowPart611 mesh90to90LowPart614
private theorem mesh90to90LowPart610_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart610 ⟨⟨7/16,119/256⟩,⟨0,1/4⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart611_ok,mesh90to90LowPart614_ok⟩

private def mesh90to90LowPart618 : Tree := centroidTree%
  "62536 62586 62599 62582 a 62596 62578 a s s s 62536 62561 62573 s 62569 s s a 62485 62536 62512 a s 62541 62505 a 62534 62499 a s s"
  "a"
private theorem mesh90to90LowPart618_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart618 ⟨⟨7/16,231/512⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart619 : Tree := centroidTree%
  "62484 62448 a 62477 62441 a s 62470 62434 a 62463 62427 a s s 62413 62377 a 62417 s 62410 s a"
private theorem mesh90to90LowPart619_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart619 ⟨⟨231/512,119/256⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart617 : Tree := .split .a mesh90to90LowPart618 mesh90to90LowPart619
private theorem mesh90to90LowPart617_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart617 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨7/8,113/128⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart618_ok,mesh90to90LowPart619_ok⟩

private def mesh90to90LowPart620 : Tree := centroidTree%
  "62598 62563 a 62592 62556 a s 62585 62550 a 62579 62543 a s s 62527 62492 a 62521 62485 a s 62514 62478 a 62518 s s a 62467 62396 a"
  "62454 62382 a s a"
private theorem mesh90to90LowPart620_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart620 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨113/128,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart616 : Tree := .split .s mesh90to90LowPart617 mesh90to90LowPart620
private theorem mesh90to90LowPart616_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart616 ⟨⟨7/16,119/256⟩,⟨1/4,3/8⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart617_ok,mesh90to90LowPart620_ok⟩

private def mesh90to90LowPart621 : Tree := centroidTree%
  "62536 7063270468 a 7012938906 7180710995 a s 7264597018 7549809620 a 7751136290 s a 7465923746 8304784405 a s"
private theorem mesh90to90LowPart621_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart621 ⟨⟨7/16,119/256⟩,⟨3/8,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart615 : Tree := .split .r mesh90to90LowPart616 mesh90to90LowPart621
private theorem mesh90to90LowPart615_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart615 ⟨⟨7/16,119/256⟩,⟨1/4,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart616_ok,mesh90to90LowPart621_ok⟩

private def mesh90to90LowPart609 : Tree := .split .r mesh90to90LowPart610 mesh90to90LowPart615
private theorem mesh90to90LowPart609_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart609 ⟨⟨7/16,119/256⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart610_ok,mesh90to90LowPart615_ok⟩

private def mesh90to90LowPart622 : Tree := centroidTree%
  "62352 62281 a 62338 62266 a s 62324 62252 a 62310 62237 a s s 62209 62137 a 62194 62122 a s 62202 s a"
private theorem mesh90to90LowPart622_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart622 ⟨⟨119/256,63/128⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart608 : Tree := .split .a mesh90to90LowPart609 mesh90to90LowPart622
private theorem mesh90to90LowPart608_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart608 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,57/64⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart609_ok,mesh90to90LowPart622_ok⟩

private def mesh90to90LowPart623 : Tree := centroidTree%
  "62572 62536 a 62566 62530 a s 62570 s 62557 s 62512 a 62440 62368 a 62426 62354 a s 62413 62340 a 62399 62326 a s s a 62296 62223 a"
  "62304 s 62290 s 62173 a a"
private theorem mesh90to90LowPart623_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart623 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨57/64,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart607 : Tree := .split .s mesh90to90LowPart608 mesh90to90LowPart623
private theorem mesh90to90LowPart607_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart607 ⟨⟨7/16,63/128⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart608_ok,mesh90to90LowPart623_ok⟩

private def mesh90to90LowPart624 : Tree := centroidTree%
  "62088 61942 a 62057 61910 a s 62026 61878 a 61995 61846 a s s 61795 61647 a 61811 s 61778 s a"
private theorem mesh90to90LowPart624_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart624 ⟨⟨63/128,35/64⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart606 : Tree := .split .a mesh90to90LowPart607 mesh90to90LowPart624
private theorem mesh90to90LowPart606_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart606 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart607_ok,mesh90to90LowPart624_ok⟩

private def mesh90to90LowPart625 : Tree := centroidTree%
  "62531 62459 a 62518 62445 a s 62505 62432 a 62514 s s 62501 s 62408 a 62262 62114 a 62233 62084 a s 62205 62055 a 62177 62025 a s s"
  "a 62013 61712 a 61952 61646 a s a"
private theorem mesh90to90LowPart625_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart625 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart605 : Tree := .split .s mesh90to90LowPart606 mesh90to90LowPart625
private theorem mesh90to90LowPart605_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart605 ⟨⟨7/16,35/64⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart606_ok,mesh90to90LowPart625_ok⟩

private def mesh90to90LowPart626 : Tree := centroidTree%
  "61549 61249 a 61478 61173 a s 61407 61096 a 61335 61019 a s s 60945 60637 a 60974 s 60893 s a"
private theorem mesh90to90LowPart626_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart626 ⟨⟨35/64,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart604 : Tree := .split .a mesh90to90LowPart605 mesh90to90LowPart626
private theorem mesh90to90LowPart604_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart604 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart605_ok,mesh90to90LowPart626_ok⟩

private def mesh90to90LowPart627 : Tree := centroidTree%
  "62450 62300 a 62424 62273 a s 62398 62246 a 62372 62219 a s s 62392 s 62195 62084 s a 61891 61580 a 61830 61514 a s 61769 61448 a 6509621612"
  "s s a 61370 60733 a 61231 60573 a s a"
private theorem mesh90to90LowPart627_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart627 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart603 : Tree := .split .s mesh90to90LowPart604 mesh90to90LowPart627
private theorem mesh90to90LowPart603_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart603 ⟨⟨7/16,21/32⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart604_ok,mesh90to90LowPart627_ok⟩

private def mesh90to90LowPart628 : Tree := centroidTree%
  "60442 33614247 a 60260 33614043 a s 6509620118 s 59429 a"
private theorem mesh90to90LowPart628_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart628 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart602 : Tree := .split .a mesh90to90LowPart603 mesh90to90LowPart628
private theorem mesh90to90LowPart602_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart602 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart603_ok,mesh90to90LowPart628_ok⟩

private def mesh90to90LowPart588 : Tree := .split .s mesh90to90LowPart589 mesh90to90LowPart602
private theorem mesh90to90LowPart588_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart588 ⟨⟨7/16,7/8⟩,⟨0,1/2⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart589_ok,mesh90to90LowPart602_ok⟩

private def mesh90to90LowPart629 : Tree := centroidTree%
  "60774 61614 6509622238 s 6509621901 a s 33614346 6509620578 s 6509620106 a 6509621175 s a 6509621934 6509620854 a s"
private theorem mesh90to90LowPart629_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart629 ⟨⟨7/16,7/8⟩,⟨1/2,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart587 : Tree := .split .r mesh90to90LowPart588 mesh90to90LowPart629
private theorem mesh90to90LowPart587_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart587 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart588_ok,mesh90to90LowPart629_ok⟩

private def mesh90to90LowPart5 : Tree := .split .a mesh90to90LowPart6 mesh90to90LowPart587
private theorem mesh90to90LowPart5_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart6_ok,mesh90to90LowPart587_ok⟩

private def mesh90to90LowPart3 : Tree := .split .s mesh90to90LowPart4 mesh90to90LowPart5
private theorem mesh90to90LowPart3_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart4_ok,mesh90to90LowPart5_ok⟩

private def mesh90to90LowPart631 : Tree := centroidTree%
  "33609677 33611625 33612557 33613463 33613116 a s 33612557 33612558 33611995 a s a s 33611625 33612061 33610977 a s a s 33609677 33610794 33609781 a 6509615792 s 6509614673 a s a"
private theorem mesh90to90LowPart631_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart631 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart632 : Tree := centroidTree%
  "33613392 33612817 a 33613118 33612519 a s 58674 s 33612501 33611879 s a 6509617234 a 6509618458 56078 a s 6509615937 a"
private theorem mesh90to90LowPart632_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart632 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart630 : Tree := .split .s mesh90to90LowPart631 mesh90to90LowPart632
private theorem mesh90to90LowPart630_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart630 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart631_ok,mesh90to90LowPart632_ok⟩

private def mesh90to90LowPart2 : Tree := .split .a mesh90to90LowPart3 mesh90to90LowPart630
private theorem mesh90to90LowPart2_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart3_ok,mesh90to90LowPart630_ok⟩

private def mesh90to90LowPart0 : Tree := .split .s mesh90to90LowPart1 mesh90to90LowPart2
private theorem mesh90to90LowPart0_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart1_ok,mesh90to90LowPart2_ok⟩

private def mesh90to90LowPart634 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh90to90LowPart634_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart634 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart635 : Tree := centroidTree%
  "33607600 33608540 s 6509613530 a 6509613676 s 33606484 33604798 s 33604794 a 33603112 33601000 a s a 6509611342 46725 a s 33603091 33601377 a 33600166 s 33599653 33597923 a 33595963 s a"
  "33596205 F a s a"
private theorem mesh90to90LowPart635_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart635 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90LowPart633 : Tree := .split .s mesh90to90LowPart634 mesh90to90LowPart635
private theorem mesh90to90LowPart633_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowPart633 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart634_ok,mesh90to90LowPart635_ok⟩

def mesh90to90LowTree : Tree := .split .a mesh90to90LowPart0 mesh90to90LowPart633
private theorem mesh90to90LowTree_ok : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90LowPart0_ok,mesh90to90LowPart633_ok⟩

theorem mesh90to90Low_accepted : Mesh.accepts markedRegister (1/32) mesh90to90Low mesh90to90LowTree mesh90to90Domain = true := mesh90to90LowTree_ok

def mesh90to90High : Band := ⟨89,89,1065/1000,4499/1000⟩

private def mesh90to90HighPart1 : Tree := centroidTree%
  "33605371"
private theorem mesh90to90HighPart1_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart1 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart4 : Tree := centroidTree%
  "33613463"
private theorem mesh90to90HighPart4_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart4 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart7 : Tree := centroidTree%
  "62434"
private theorem mesh90to90HighPart7_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart7 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart9 : Tree := centroidTree%
  "J"
private theorem mesh90to90HighPart9_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart9 ⟨⟨0,7/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart12 : Tree := centroidTree%
  "J"
private theorem mesh90to90HighPart12_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart12 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart14 : Tree := centroidTree%
  "J J 6627063552 a 6627063552 r s 33611499 r 6677394801 7029716337 a 7029716337 r 6845167315 7600141766 a 7600142080 r s 33611499 r a"
private theorem mesh90to90HighPart14_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart14 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,29/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart15 : Tree := centroidTree%
  "6593509514 6727727027 a 6660618388 6962608015 a s 7197488810 F a 7918909057 F a s a 6962608301 6509623024 a r 33611422 r"
private theorem mesh90to90HighPart15_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart15 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨29/32,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart13 : Tree := .split .s mesh90to90HighPart14 mesh90to90HighPart15
private theorem mesh90to90HighPart13_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart13 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart14_ok,mesh90to90HighPart15_ok⟩

private def mesh90to90HighPart11 : Tree := .split .a mesh90to90HighPart12 mesh90to90HighPart13
private theorem mesh90to90HighPart11_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart11 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart12_ok,mesh90to90HighPart13_ok⟩

private def mesh90to90HighPart20 : Tree := centroidTree%
  "J"
private theorem mesh90to90HighPart20_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart20 ⟨⟨7/32,35/128⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart21 : Tree := centroidTree%
  "J F J 6576732535 a r F J 6593509804 a r s 63562 r s F J 6593509590 a r F 6576732488 6627064007 a r s 6627063913 r F 6610286906 6677395640 a"
  "r F 6643841324 6744504489 a r s 6744504390 r s a"
private theorem mesh90to90HighPart21_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart21 ⟨⟨35/128,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart19 : Tree := .split .a mesh90to90HighPart20 mesh90to90HighPart21
private theorem mesh90to90HighPart19_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart19 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart20_ok,mesh90to90HighPart21_ok⟩

private def mesh90to90HighPart22 : Tree := centroidTree%
  "F"
private theorem mesh90to90HighPart22_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart22 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart18 : Tree := .split .r mesh90to90HighPart19 mesh90to90HighPart22
private theorem mesh90to90HighPart18_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart18 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart19_ok,mesh90to90HighPart22_ok⟩

private def mesh90to90HighPart26 : Tree := centroidTree%
  "J 6577060385 s 6577387956 F 522493 719069 a r F 522509 719087 a r s s a"
private theorem mesh90to90HighPart26_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart26 ⟨⟨7/32,35/128⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart27 : Tree := centroidTree%
  "F 6594558263 6627064223 a r F 6628112715 6677395857 a r s F 6661667166 6761281924 a r F 6728776050 F a r s s F 6710950173 6828390553 a r F 6794836239 F a"
  "r s F F F a r F s s a"
private theorem mesh90to90HighPart27_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart27 ⟨⟨35/128,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart25 : Tree := .split .a mesh90to90HighPart26 mesh90to90HighPart27
private theorem mesh90to90HighPart25_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart25 ⟨⟨7/32,21/64⟩,⟨0,1/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart26_ok,mesh90to90HighPart27_ok⟩

private def mesh90to90HighPart28 : Tree := centroidTree%
  "6643841060 7449147428 a"
private theorem mesh90to90HighPart28_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart28 ⟨⟨7/32,21/64⟩,⟨1/4,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart24 : Tree := .split .r mesh90to90HighPart25 mesh90to90HighPart28
private theorem mesh90to90HighPart24_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart24 ⟨⟨7/32,21/64⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart25_ok,mesh90to90HighPart28_ok⟩

private def mesh90to90HighPart29 : Tree := centroidTree%
  "F"
private theorem mesh90to90HighPart29_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart29 ⟨⟨7/32,21/64⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart23 : Tree := .split .r mesh90to90HighPart24 mesh90to90HighPart29
private theorem mesh90to90HighPart23_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart23 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart24_ok,mesh90to90HighPart29_ok⟩

private def mesh90to90HighPart17 : Tree := .split .s mesh90to90HighPart18 mesh90to90HighPart23
private theorem mesh90to90HighPart17_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart17 ⟨⟨7/32,21/64⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart18_ok,mesh90to90HighPart23_ok⟩

private def mesh90to90HighPart31 : Tree := centroidTree%
  "6727727219 F 6694172740 6828390333 a r s 6828390505 r F 6778058803 6945830828 a r F 6878722083 F a r s 7147157574 r s 7432370026 7432370026 r F 8439002949 r s a F"
  "6509622944 r F 6509622903 r s a 33611346 r"
private theorem mesh90to90HighPart31_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart31 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart32 : Tree := centroidTree%
  "F F a F s F a 6509623332 6509623298 6509623036 a s 6509622863 6509622748 6509622450 a s a r 56837 r"
private theorem mesh90to90HighPart32_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart32 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart30 : Tree := .split .s mesh90to90HighPart31 mesh90to90HighPart32
private theorem mesh90to90HighPart30_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart30 ⟨⟨21/64,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart31_ok,mesh90to90HighPart32_ok⟩

private def mesh90to90HighPart16 : Tree := .split .a mesh90to90HighPart17 mesh90to90HighPart30
private theorem mesh90to90HighPart16_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart16 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart17_ok,mesh90to90HighPart30_ok⟩

private def mesh90to90HighPart10 : Tree := .split .s mesh90to90HighPart11 mesh90to90HighPart16
private theorem mesh90to90HighPart10_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart10 ⟨⟨7/32,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart11_ok,mesh90to90HighPart16_ok⟩

private def mesh90to90HighPart8 : Tree := .split .a mesh90to90HighPart9 mesh90to90HighPart10
private theorem mesh90to90HighPart8_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart8 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart9_ok,mesh90to90HighPart10_ok⟩

private def mesh90to90HighPart6 : Tree := .split .s mesh90to90HighPart7 mesh90to90HighPart8
private theorem mesh90to90HighPart6_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart6 ⟨⟨0,7/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart7_ok,mesh90to90HighPart8_ok⟩

private def mesh90to90HighPart34 : Tree := centroidTree%
  "60774 61614 62027 7365260254 F a 6509622238 r s F 6509621831 r F 6509622086 r s a 33611575 r s 6509621418 6509621178 a 33611652 r 6509621591 6509621018 a 33611575 r s a"
  "s 6509620578 6509620106 a 6509620815 6509619669 a s a"
private theorem mesh90to90HighPart34_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart34 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart37 : Tree := centroidTree%
  "F F a F s 6509622579 r F 6509622027 r F 6509621968 r s a F 6509622480 r F 6509622431 r s F 6509621909 r 6509621849 s a s 33611499 r 6509621452"
  "6509620858 a 33611499 r 6509621313 60893 a 33611422 r s a"
private theorem mesh90to90HighPart37_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart37 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart38 : Tree := centroidTree%
  "F 6509622381 6509622283 6509622145 6509621832 a s s 6509621790 6509621672 s a 6509621372 6509621239 s a r 6509616718 F 33597985 F 33597885 F s a s a r r"
private theorem mesh90to90HighPart38_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart38 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart36 : Tree := .split .s mesh90to90HighPart37 mesh90to90HighPart38
private theorem mesh90to90HighPart36_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart36 ⟨⟨7/16,21/32⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart37_ok,mesh90to90HighPart38_ok⟩

private def mesh90to90HighPart40 : Tree := centroidTree%
  "6509620854"
private theorem mesh90to90HighPart40_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart40 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart42 : Tree := centroidTree%
  "6509620118 F s F a"
private theorem mesh90to90HighPart42_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart42 ⟨⟨21/32,7/8⟩,⟨0,1/2⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart44 : Tree := centroidTree%
  "33611346"
private theorem mesh90to90HighPart44_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart44 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart46 : Tree := centroidTree%
  "56837"
private theorem mesh90to90HighPart46_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart46 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart48 : Tree := centroidTree%
  "6509616603"
private theorem mesh90to90HighPart48_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart48 ⟨⟨21/32,7/8⟩,⟨1/2,3/4⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart50 : Tree := centroidTree%
  "33597835"
private theorem mesh90to90HighPart50_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart50 ⟨⟨21/32,7/8⟩,⟨3/4,7/8⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart51 : Tree := centroidTree%
  "F 33586233 F s 33586233 33586198 F s 33586198 F s a s a 33586233 33586198 33586181 F r s 33586198 33586181 F r s a s 33586233 33586198 33586181 F r"
  "s 33586198 33586181 F r s a s a a a"
private theorem mesh90to90HighPart51_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart51 ⟨⟨21/32,7/8⟩,⟨7/8,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart49 : Tree := .split .r mesh90to90HighPart50 mesh90to90HighPart51
private theorem mesh90to90HighPart49_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart49 ⟨⟨21/32,7/8⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart50_ok,mesh90to90HighPart51_ok⟩

private def mesh90to90HighPart47 : Tree := .split .r mesh90to90HighPart48 mesh90to90HighPart49
private theorem mesh90to90HighPart47_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart47 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart48_ok,mesh90to90HighPart49_ok⟩

private def mesh90to90HighPart45 : Tree := .split .s mesh90to90HighPart46 mesh90to90HighPart47
private theorem mesh90to90HighPart45_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart45 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart46_ok,mesh90to90HighPart47_ok⟩

private def mesh90to90HighPart43 : Tree := .split .s mesh90to90HighPart44 mesh90to90HighPart45
private theorem mesh90to90HighPart43_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart43 ⟨⟨21/32,7/8⟩,⟨1/2,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart44_ok,mesh90to90HighPart45_ok⟩

private def mesh90to90HighPart41 : Tree := .split .r mesh90to90HighPart42 mesh90to90HighPart43
private theorem mesh90to90HighPart41_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart41 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart42_ok,mesh90to90HighPart43_ok⟩

private def mesh90to90HighPart39 : Tree := .split .s mesh90to90HighPart40 mesh90to90HighPart41
private theorem mesh90to90HighPart39_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart39 ⟨⟨21/32,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart40_ok,mesh90to90HighPart41_ok⟩

private def mesh90to90HighPart35 : Tree := .split .a mesh90to90HighPart36 mesh90to90HighPart39
private theorem mesh90to90HighPart35_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart35 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart36_ok,mesh90to90HighPart39_ok⟩

private def mesh90to90HighPart33 : Tree := .split .s mesh90to90HighPart34 mesh90to90HighPart35
private theorem mesh90to90HighPart33_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart33 ⟨⟨7/16,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart34_ok,mesh90to90HighPart35_ok⟩

private def mesh90to90HighPart5 : Tree := .split .a mesh90to90HighPart6 mesh90to90HighPart33
private theorem mesh90to90HighPart5_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart5 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart6_ok,mesh90to90HighPart33_ok⟩

private def mesh90to90HighPart3 : Tree := .split .s mesh90to90HighPart4 mesh90to90HighPart5
private theorem mesh90to90HighPart3_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart3 ⟨⟨0,7/8⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart4_ok,mesh90to90HighPart5_ok⟩

private def mesh90to90HighPart53 : Tree := centroidTree%
  "33609677 6509618835 6509618586 a s 6509618835 a"
private theorem mesh90to90HighPart53_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart53 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,3/4⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart56 : Tree := centroidTree%
  "6509620154"
private theorem mesh90to90HighPart56_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart56 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,7/8⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart58 : Tree := centroidTree%
  "6509619289"
private theorem mesh90to90HighPart58_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart58 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,15/16⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart60 : Tree := centroidTree%
  "6509618856"
private theorem mesh90to90HighPart60_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart60 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,31/32⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart62 : Tree := centroidTree%
  "F"
private theorem mesh90to90HighPart62_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart62 ⟨⟨7/8,21/16⟩,⟨0,1/2⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart64 : Tree := centroidTree%
  "6509616641 F a"
private theorem mesh90to90HighPart64_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart64 ⟨⟨7/8,21/16⟩,⟨1/2,3/4⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart66 : Tree := centroidTree%
  "33597885"
private theorem mesh90to90HighPart66_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart66 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨31/32,63/64⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart68 : Tree := centroidTree%
  "33597835"
private theorem mesh90to90HighPart68_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart68 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,127/128⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart71 : Tree := centroidTree%
  "33597810"
private theorem mesh90to90HighPart71_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart71 ⟨⟨7/8,35/32⟩,⟨3/4,7/8⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart74 : Tree := centroidTree%
  "33586198 33586181 C r s 33586198 33586181 C r s a 33586198 33586181 C r s 33586198 33586181 C r s a a"
private theorem mesh90to90HighPart74_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart74 ⟨⟨7/8,119/128⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart75 : Tree := centroidTree%
  "33586198 33586181 C r s 33586198 33586181 C r s a 33586198 33586181 C r s 33586198 33586181 C r s a a"
private theorem mesh90to90HighPart75_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart75 ⟨⟨119/128,63/64⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart73 : Tree := .split .a mesh90to90HighPart74 mesh90to90HighPart75
private theorem mesh90to90HighPart73_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart73 ⟨⟨7/8,63/64⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart74_ok,mesh90to90HighPart75_ok⟩

private def mesh90to90HighPart77 : Tree := centroidTree%
  "33586198 33586181 C r s 33586198 33586181 C r s a 33586198 F C r s 33586198 F C r s a a"
private theorem mesh90to90HighPart77_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart77 ⟨⟨63/64,133/128⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart78 : Tree := centroidTree%
  "33586198 F C r s 33586198 F C r s a 33586198 F C r s 33586198 F s a a"
private theorem mesh90to90HighPart78_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart78 ⟨⟨133/128,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart76 : Tree := .split .a mesh90to90HighPart77 mesh90to90HighPart78
private theorem mesh90to90HighPart76_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart76 ⟨⟨63/64,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart77_ok,mesh90to90HighPart78_ok⟩

private def mesh90to90HighPart72 : Tree := .split .a mesh90to90HighPart73 mesh90to90HighPart76
private theorem mesh90to90HighPart72_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart72 ⟨⟨7/8,35/32⟩,⟨7/8,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart73_ok,mesh90to90HighPart76_ok⟩

private def mesh90to90HighPart70 : Tree := .split .r mesh90to90HighPart71 mesh90to90HighPart72
private theorem mesh90to90HighPart70_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart70 ⟨⟨7/8,35/32⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart71_ok,mesh90to90HighPart72_ok⟩

private def mesh90to90HighPart79 : Tree := centroidTree%
  "F 33586198 F s F a r F a F a F a"
private theorem mesh90to90HighPart79_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart79 ⟨⟨35/32,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart69 : Tree := .split .a mesh90to90HighPart70 mesh90to90HighPart79
private theorem mesh90to90HighPart69_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart69 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨127/128,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart70_ok,mesh90to90HighPart79_ok⟩

private def mesh90to90HighPart67 : Tree := .split .s mesh90to90HighPart68 mesh90to90HighPart69
private theorem mesh90to90HighPart67_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart67 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨63/64,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart68_ok,mesh90to90HighPart69_ok⟩

private def mesh90to90HighPart65 : Tree := .split .s mesh90to90HighPart66 mesh90to90HighPart67
private theorem mesh90to90HighPart65_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart65 ⟨⟨7/8,21/16⟩,⟨3/4,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart66_ok,mesh90to90HighPart67_ok⟩

private def mesh90to90HighPart63 : Tree := .split .r mesh90to90HighPart64 mesh90to90HighPart65
private theorem mesh90to90HighPart63_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart63 ⟨⟨7/8,21/16⟩,⟨1/2,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart64_ok,mesh90to90HighPart65_ok⟩

private def mesh90to90HighPart61 : Tree := .split .r mesh90to90HighPart62 mesh90to90HighPart63
private theorem mesh90to90HighPart61_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart61 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨31/32,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart62_ok,mesh90to90HighPart63_ok⟩

private def mesh90to90HighPart59 : Tree := .split .s mesh90to90HighPart60 mesh90to90HighPart61
private theorem mesh90to90HighPart59_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart59 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨15/16,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart60_ok,mesh90to90HighPart61_ok⟩

private def mesh90to90HighPart57 : Tree := .split .s mesh90to90HighPart58 mesh90to90HighPart59
private theorem mesh90to90HighPart57_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart57 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨7/8,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart58_ok,mesh90to90HighPart59_ok⟩

private def mesh90to90HighPart55 : Tree := .split .s mesh90to90HighPart56 mesh90to90HighPart57
private theorem mesh90to90HighPart55_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart55 ⟨⟨7/8,21/16⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart56_ok,mesh90to90HighPart57_ok⟩

private def mesh90to90HighPart80 : Tree := centroidTree%
  "6509615937 33607814 33606205 F s F a s 33605033 F s a s"
private theorem mesh90to90HighPart80_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart80 ⟨⟨21/16,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart54 : Tree := .split .a mesh90to90HighPart55 mesh90to90HighPart80
private theorem mesh90to90HighPart54_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart54 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨3/4,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart55_ok,mesh90to90HighPart80_ok⟩

private def mesh90to90HighPart52 : Tree := .split .s mesh90to90HighPart53 mesh90to90HighPart54
private theorem mesh90to90HighPart52_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart52 ⟨⟨7/8,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart53_ok,mesh90to90HighPart54_ok⟩

private def mesh90to90HighPart2 : Tree := .split .a mesh90to90HighPart3 mesh90to90HighPart52
private theorem mesh90to90HighPart2_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart2 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart3_ok,mesh90to90HighPart52_ok⟩

private def mesh90to90HighPart0 : Tree := .split .s mesh90to90HighPart1 mesh90to90HighPart2
private theorem mesh90to90HighPart0_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart0 ⟨⟨0,7/4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart1_ok,mesh90to90HighPart2_ok⟩

private def mesh90to90HighPart82 : Tree := centroidTree%
  "33605371 33594023 33600312 33605371 33602957 33603701 s a 33602957 33602193 s 33602957 33600679 s a a s s a"
private theorem mesh90to90HighPart82_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart82 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1/2⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart83 : Tree := centroidTree%
  "6509616009 33606484 33604798 s 33604794 a 33603112 33601000 a s a 6509611342 F F a s 33601157 F s a s 33603091 33601377 a 33600166 s 33599653 33597923 a 33595963 s a"
  "F F a s a"
private theorem mesh90to90HighPart83_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart83 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨1/2,1⟩,⟨0,1⟩⟩=true := by decide +kernel

private def mesh90to90HighPart81 : Tree := .split .s mesh90to90HighPart82 mesh90to90HighPart83
private theorem mesh90to90HighPart81_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighPart81 ⟨⟨7/4,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart82_ok,mesh90to90HighPart83_ok⟩

def mesh90to90HighTree : Tree := .split .a mesh90to90HighPart0 mesh90to90HighPart81
private theorem mesh90to90HighTree_ok : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighTree ⟨⟨0,7/2⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true := Bool.and_eq_true_iff.mpr ⟨mesh90to90HighPart0_ok,mesh90to90HighPart81_ok⟩

theorem mesh90to90High_accepted : Mesh.accepts markedRegister (1) mesh90to90High mesh90to90HighTree mesh90to90Domain = true := mesh90to90HighTree_ok

theorem mesh90to90_bound {n : ℕ} (hn : 90 ≤ n) (hN : n ≤ 90) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨90,90,52,7/2,2213/1000⟩
  apply degreeBound_of_atlasWith (Mesh.accepts markedRegister) (Mesh.normalized marked_supports) e
    (.split 5 mesh90to90High mesh90to90HighTree (.low mesh90to90Low mesh90to90LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,mesh90to90High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^5 = 1/32 by norm_num]
  exact mesh90to90Low_accepted

end Borcea.FiniteExclusions.SharpLog
