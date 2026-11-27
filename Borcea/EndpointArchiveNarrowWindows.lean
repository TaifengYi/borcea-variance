import Borcea.EndpointArchiveCutTree

namespace Borcea.ArchiveSymbol.NarrowWindows

open ExteriorArchiveBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem s4_0 : LeafOK (boxWindow ⟨44000000000,50000000000,0,166666667⟩ 9 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=7) (by decide +kernel) (by decide +kernel)

def box4 : Box := ⟨44000000000,50000000000,0,166666667⟩
def tree4 : CutTree := .leaf 9
theorem ok4 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree4 box4 := s4_0

private theorem s5_0 : LeafOK (boxWindow ⟨50000000000,60000000000,0,200000000⟩ 16 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=7) (by decide +kernel) (by decide +kernel)

def box5 : Box := ⟨50000000000,60000000000,0,200000000⟩
def tree5 : CutTree := .leaf 16
theorem ok5 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree5 box5 := s5_0

private theorem s6_0 : LeafOK (boxWindow ⟨60000000000,70000000000,0,233333334⟩ 12 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=9) (by decide +kernel) (by decide +kernel)

def box6 : Box := ⟨60000000000,70000000000,0,233333334⟩
def tree6 : CutTree := .leaf 12
theorem ok6 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree6 box6 := s6_0

private theorem s7_0 : LeafOK (boxWindow ⟨70000000000,80000000000,0,266666667⟩ 22 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=10) (by decide +kernel) (by decide +kernel)

def box7 : Box := ⟨70000000000,80000000000,0,266666667⟩
def tree7 : CutTree := .leaf 22
theorem ok7 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree7 box7 := s7_0

private theorem s8_0 : LeafOK (boxWindow ⟨80000000000,85000000000,0,300000000⟩ 20 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=11) (by decide +kernel) (by decide +kernel)

private theorem s8_1 : LeafOK (boxWindow ⟨85000000000,90000000000,0,300000000⟩ 20 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=11) (by decide +kernel) (by decide +kernel)

def box8 : Box := ⟨80000000000,90000000000,0,300000000⟩
def tree8 : CutTree := (.splitK (.leaf 20) (.leaf 20))
theorem ok8 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree8 box8 := ⟨s8_0,s8_1⟩

private theorem s9_0 : LeafOK (boxWindow ⟨90000000000,95000000000,0,333333334⟩ 23 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=12) (by decide +kernel) (by decide +kernel)

private theorem s9_1 : LeafOK (boxWindow ⟨95000000000,100000000000,0,333333334⟩ 23 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=12) (by decide +kernel) (by decide +kernel)

def box9 : Box := ⟨90000000000,100000000000,0,333333334⟩
def tree9 : CutTree := (.splitK (.leaf 23) (.leaf 23))
theorem ok9 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree9 box9 := ⟨s9_0,s9_1⟩

private theorem s10_0 : LeafOK (boxWindow ⟨100000000000,105000000000,0,366666667⟩ 27 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=13) (by decide +kernel) (by decide +kernel)

private theorem s10_1 : LeafOK (boxWindow ⟨105000000000,107500000000,0,366666667⟩ 23 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=13) (by decide +kernel) (by decide +kernel)

private theorem s10_2 : LeafOK (boxWindow ⟨107500000000,110000000000,0,366666667⟩ 24 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=13) (by decide +kernel) (by decide +kernel)

def box10 : Box := ⟨100000000000,110000000000,0,366666667⟩
def tree10 : CutTree := (.splitK (.leaf 27) ((.splitK (.leaf 23) (.leaf 24))))
theorem ok10 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree10 box10 := ⟨s10_0,⟨s10_1,s10_2⟩⟩

private theorem s11_0 : LeafOK (boxWindow ⟨110000000000,112500000000,0,400000000⟩ 27 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=14) (by decide +kernel) (by decide +kernel)

private theorem s11_1 : LeafOK (boxWindow ⟨112500000000,115000000000,0,400000000⟩ 29 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=14) (by decide +kernel) (by decide +kernel)

private theorem s11_2 : LeafOK (boxWindow ⟨115000000000,116250000000,0,400000000⟩ 29 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=14) (by decide +kernel) (by decide +kernel)

private theorem s11_3 : LeafOK (boxWindow ⟨116250000000,117500000000,0,400000000⟩ 25 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=14) (by decide +kernel) (by decide +kernel)

private theorem s11_4 : LeafOK (boxWindow ⟨117500000000,118750000000,0,400000000⟩ 26 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=15) (by decide +kernel) (by decide +kernel)

private theorem s11_5 : LeafOK (boxWindow ⟨118750000000,120000000000,0,400000000⟩ 27 2) 14 (2/5) (1/1000) :=
  LeafOK.of_prefix (stop:=15) (by decide +kernel) (by decide +kernel)

def box11 : Box := ⟨110000000000,120000000000,0,400000000⟩
def tree11 : CutTree := (.splitK ((.splitK (.leaf 27) (.leaf 29))) ((.splitK ((.splitK (.leaf 29) (.leaf 25))) ((.splitK (.leaf 26) (.leaf 27))))))
theorem ok11 : TreeOK (fun _=>2) 14 (2/5) (1/1000) tree11 box11 := ⟨⟨s11_0,s11_1⟩,⟨⟨s11_2,s11_3⟩,⟨s11_4,s11_5⟩⟩⟩

private theorem cover_one {t : CutTree} {b : Box} (h : TreeOK (fun _=>2) 14 (2/5) (1/1000) t b)
    {K y : ℝ} (hb : b.contains K y) : ∃ w : Window ℚ,
    LeafOK w 14 (2/5) (1/1000) ∧ w.real.kl≤K ∧ K≤w.real.ku ∧ w.real.yl≤y ∧ y≤w.real.yu ∧ w.drift=2 := by
  obtain ⟨c,hc,hp⟩ := t.cover b hb
  obtain ⟨h1,h2,h3,h4⟩ := boxWindow_contains c.2 2 hp
  exact ⟨_,treeOK_mem h hc,h1,h2,h3,h4,rfl⟩

theorem cover {K y : ℝ} (hl : 22/5≤K) (hu : K≤12) (h0 : 0≤y) (hy : y≤K/300) : ∃ w : Window ℚ,
    LeafOK w 14 (2/5) (1/1000) ∧ w.real.kl≤K ∧ K≤w.real.ku ∧ w.real.yl≤y ∧ y≤w.real.yu ∧ w.drift=2 := by
  by_cases h4 : K≤5
  · apply cover_one ok4
    unfold Box.contains box4
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  by_cases h5 : K≤6
  · apply cover_one ok5
    unfold Box.contains box5
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  by_cases h6 : K≤7
  · apply cover_one ok6
    unfold Box.contains box6
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  by_cases h7 : K≤8
  · apply cover_one ok7
    unfold Box.contains box7
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  by_cases h8 : K≤9
  · apply cover_one ok8
    unfold Box.contains box8
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  by_cases h9 : K≤10
  · apply cover_one ok9
    unfold Box.contains box9
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  by_cases h10 : K≤11
  · apply cover_one ok10
    unfold Box.contains box10
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  apply cover_one ok11
  unfold Box.contains box11
  norm_num <;> constructor <;> repeat' first | constructor | linarith

end Borcea.ArchiveSymbol.NarrowWindows
