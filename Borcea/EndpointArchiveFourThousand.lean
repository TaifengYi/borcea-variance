import Borcea.EndpointArchiveFiveThousandComplete
import Borcea.EndpointArchiveFourThousand.Ratio12To22
import Borcea.EndpointArchiveFourThousand.Ratio22To62
import Borcea.EndpointArchiveFourThousand.Ratio62To102
import Borcea.EndpointArchiveFourThousand.Ratio102To202
import Borcea.EndpointArchiveFourThousand.Ratio202To351

namespace Borcea
open ArchiveSymbol ExteriorArchiveBoxes
open ArchiveSymbol.FiveThousand

/-- Every marked endpoint violation in degrees at least 4,000 is contained in the open disk of radius six. -/
theorem EndpointViolation.radius_lt_six_4000 {n : ℕ} (hn : 4000≤n)
    {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<6 := by
  have bank := ArchiveSymbol.receipts
  by_contra! ha6
  let K := (n:ℝ)/a
  let y := 1/a
  have ha := V.radius_pos
  have hN : (4000:ℝ)≤n := by exact_mod_cast hn
  by_cases hu : 350≤((n:ℝ)-1)/a
  · obtain ⟨q,hq,hd⟩ := exterior_radial_six_of_sector endpoint_gaussian_sector (by omega : 2≤n) z i ha6 V.mark_eq hu V.total
    exact (V.outside q hq).not_ge hd
  have hku : K≤351 := by
    have he : ((n:ℝ)-1)/a=K-y := by dsimp [K,y]; ring
    have hy : y≤1 := (div_le_one ha).mpr (by linarith)
    linarith only [he,hy,hu]
  have ha11 : 11≤a := by have hh := (div_le_iff₀ ha).mp hku; linarith only [hh,hN]
  have hex := exp_le_milli ha11
  have h0 : 0≤y := by dsimp [y]; positivity
  have hky : y≤K/4000 := by
    dsimp [K,y]; rw [div_le_div_iff₀ ha (by norm_num)]; field_simp; linarith
  have h12 : 12<K := V.exterior_ratio_gt_twelve_300 (by omega)
  have hlow := (lt_div_iff₀ ha).mp (V.exterior_ratio_gt_twenty_two_fifths_300 (by omega))
  by_cases h22 : K≤22
  · by_cases hycut : y ≤ 22/5000
    · refine exclude_tree (by omega) V ha6 bank (m:=none) FiveThousand.Ratio12To22.checked ?_ ?_ hex ?_
      · change FiveThousand.Ratio12To22.box.contains K y
        unfold Box.contains FiveThousand.Ratio12To22.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inr ⟨hlow.le,le_rfl⟩
      · intro M h; contradiction
    · refine exclude_tree (by omega) V ha6 bank (m:=none) FourThousand.Ratio12To22.checked ?_ ?_ hex ?_
      · change FourThousand.Ratio12To22.box.contains K y
        unfold Box.contains FourThousand.Ratio12To22.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inr ⟨hlow.le,le_rfl⟩
      · intro M h; contradiction
  by_cases h62 : K≤62
  · by_cases hycut : y ≤ 62/5000
    · refine exclude_tree (by omega) V ha6 bank (m:=some 23) FiveThousand.Ratio22To62.checked ?_ ?_ hex ?_
      · change FiveThousand.Ratio22To62.box.contains K y
        unfold Box.contains FiveThousand.Ratio22To62.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
      · intro M he; cases he; refine ⟨by norm_num,?_⟩
        have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
        simpa using hc.1
    · refine exclude_tree (by omega) V ha6 bank (m:=some 23) FourThousand.Ratio22To62.checked ?_ ?_ hex ?_
      · change FourThousand.Ratio22To62.box.contains K y
        unfold Box.contains FourThousand.Ratio22To62.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
      · intro M he; cases he; refine ⟨by norm_num,?_⟩
        have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
        simpa using hc.1
  by_cases h102 : K≤102
  · by_cases hycut : y ≤ 102/5000
    · refine exclude_tree (by omega) V ha6 bank (m:=some 18) FiveThousand.Ratio62To102.checked ?_ ?_ hex ?_
      · change FiveThousand.Ratio62To102.box.contains K y
        unfold Box.contains FiveThousand.Ratio62To102.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
      · intro M he; cases he; refine ⟨by norm_num,?_⟩
        have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
        simpa using hc.2.1 (by change (62:ℝ)≤K; linarith)
    · refine exclude_tree (by omega) V ha6 bank (m:=some 18) FourThousand.Ratio62To102.checked ?_ ?_ hex ?_
      · change FourThousand.Ratio62To102.box.contains K y
        unfold Box.contains FourThousand.Ratio62To102.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
      · intro M he; cases he; refine ⟨by norm_num,?_⟩
        have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
        simpa using hc.2.1 (by change (62:ℝ)≤K; linarith)
  by_cases h202 : K≤202
  · by_cases hycut : y ≤ 202/5000
    · refine exclude_tree (by omega) V ha6 bank (m:=some 15) FiveThousand.Ratio102To202.checked ?_ ?_ hex ?_
      · change FiveThousand.Ratio102To202.box.contains K y
        unfold Box.contains FiveThousand.Ratio102To202.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
      · intro M he; cases he; refine ⟨by norm_num,?_⟩
        have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
        simpa using hc.2.2 (by change (102:ℝ)≤K; linarith)
    · refine exclude_tree (by omega) V ha6 bank (m:=some 15) FourThousand.Ratio102To202.checked ?_ ?_ hex ?_
      · change FourThousand.Ratio102To202.box.contains K y
        unfold Box.contains FourThousand.Ratio102To202.box
        norm_num <;> constructor <;> repeat' first | constructor | linarith
      · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
      · intro M he; cases he; refine ⟨by norm_num,?_⟩
        have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
        simpa using hc.2.2 (by change (102:ℝ)≤K; linarith)
  by_cases hycut : y ≤ 351/5000
  · refine exclude_tree (by omega) V ha6 bank (m:=some 15) FiveThousand.Ratio202To351.checked ?_ ?_ hex ?_
    · change FiveThousand.Ratio202To351.box.contains K y
      unfold Box.contains FiveThousand.Ratio202To351.box
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
      simpa using hc.2.2 (by change (102:ℝ)≤K; linarith)
  · refine exclude_tree (by omega) V ha6 bank (m:=some 15) FourThousand.Ratio202To351.checked ?_ ?_ hex ?_
    · change FourThousand.Ratio202To351.box.contains K y
      unfold Box.contains FourThousand.Ratio202To351.box
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · exact Or.inl ((le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith))
    · intro M he; cases he; refine ⟨by norm_num,?_⟩
      have hc := shifted_caps (by omega) V ha6 (by change (22:ℝ)≤K; linarith) (lt_of_not_ge hu)
      simpa using hc.2.2 (by change (102:ℝ)≤K; linarith)

end Borcea

