import Borcea.EndpointArchiveThirteen.Trees
import Borcea.EndpointArchiveThirteenDrift

namespace Borcea
open ArchiveSymbol ExteriorArchiveBoxes
open ArchiveSymbol.Thirteen

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem EndpointViolation.radius_lt_thirteen_300_of_archive_symbols {n : ℕ} (hn : 300≤n)
    {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (bank : Receipts) : a<13 := by
  by_contra! ha13
  have ha6 : 6≤a := by linarith
  let K := (n:ℝ)/a
  let y := 1/a
  have ha := V.radius_pos
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  by_cases hu : 350≤((n:ℝ)-1)/a
  · obtain ⟨q,hq,hd⟩ := exterior_radial_six_of_sector endpoint_gaussian_sector (by omega : 2≤n) z i ha6 V.mark_eq hu V.total
    exact (V.outside q hq).not_ge hd
  have hku : K≤351 := by
    have he : ((n:ℝ)-1)/a=K-y := by dsimp [K,y]; ring
    have hy : y≤1 := (div_le_one ha).mpr (by linarith)
    linarith only [he,hy,hu]
  have hex := exp_le_milli (a:=a) (by linarith only [ha13])
  have h0 : 0≤y := by dsimp [y]; positivity
  have hy13 : y≤1/13 := one_div_le_one_div_of_le (by norm_num) ha13
  have hky : y≤K/300 := by
    dsimp [K,y]; rw [div_le_div_iff₀ ha (by norm_num)]; field_simp; linarith
  have h12 : 12<K := V.exterior_ratio_gt_twelve_300 hn
  have hlow := (lt_div_iff₀ ha).mp (V.exterior_ratio_gt_twenty_two_fifths_300 hn)
  have hc := sharp_caps_thirteen hn V ha13 (lt_of_not_ge hu)
  by_cases u0 : K≤14
  · refine exclude_tree hn V ha6 bank (m:=some 13) ok0 ?_ ?_ hex ?_
    · change box0.contains K y
      unfold Box.contains box0
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inr ⟨hlow.le,le_rfl⟩
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.1 (by change K≤21; linarith)
  by_cases u1 : K≤16
  · refine exclude_tree hn V ha6 bank (m:=some 13) ok1 ?_ ?_ hex ?_
    · change box1.contains K y
      unfold Box.contains box1
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inr ⟨hlow.le,le_rfl⟩
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.1 (by change K≤21; linarith)
  by_cases u2 : K≤18
  · refine exclude_tree hn V ha6 bank (m:=some 13) ok2 ?_ ?_ hex ?_
    · change box2.contains K y
      unfold Box.contains box2
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inr ⟨hlow.le,le_rfl⟩
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.1 (by change K≤21; linarith)
  by_cases u3 : K≤20
  · refine exclude_tree hn V ha6 bank (m:=some 13) ok3 ?_ ?_ hex ?_
    · change box3.contains K y
      unfold Box.contains box3
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inr ⟨hlow.le,le_rfl⟩
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.1 (by change K≤21; linarith)
  by_cases u4 : K≤21
  · refine exclude_tree hn V ha6 bank (m:=some 13) ok4 ?_ ?_ hex ?_
    · change box4.contains K y
      unfold Box.contains box4
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.1 (by change K≤21; linarith)
  by_cases u5 : K≤21.625
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok5 ?_ ?_ hex ?_
    · change box5.contains K y
      unfold Box.contains box5
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u6 : K≤22.25
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok6 ?_ ?_ hex ?_
    · change box6.contains K y
      unfold Box.contains box6
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u7 : K≤22.5625
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok7 ?_ ?_ hex ?_
    · change box7.contains K y
      unfold Box.contains box7
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u8 : K≤22.875
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok8 ?_ ?_ hex ?_
    · change box8.contains K y
      unfold Box.contains box8
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u9 : K≤23.5
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok9 ?_ ?_ hex ?_
    · change box9.contains K y
      unfold Box.contains box9
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u10 : K≤26
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok10 ?_ ?_ hex ?_
    · change box10.contains K y
      unfold Box.contains box10
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u11 : K≤31
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok11 ?_ ?_ hex ?_
    · change box11.contains K y
      unfold Box.contains box11
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u12 : K≤41
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok12 ?_ ?_ hex ?_
    · change box12.contains K y
      unfold Box.contains box12
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u13 : K≤61
  · refine exclude_tree hn V ha6 bank (m:=some 15) ok13 ?_ ?_ hex ?_
    · change box13.contains K y
      unfold Box.contains box13
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.1
  by_cases u14 : K≤151
  · refine exclude_tree hn V ha6 bank (m:=some 12) ok14 ?_ ?_ hex ?_
    · change box14.contains K y
      unfold Box.contains box14
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      simpa using hc.2.2.1 (by change (61:ℝ)≤K; linarith)
  refine exclude_tree hn V ha6 bank (m:=some 10) ok15 ?_ ?_ hex ?_
  · change box15.contains K y
    unfold Box.contains box15
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
  · intro M he; cases he; refine ⟨by norm_num,?_⟩
    simpa using hc.2.2.2 (by change (151:ℝ)≤K; linarith)

end Borcea

