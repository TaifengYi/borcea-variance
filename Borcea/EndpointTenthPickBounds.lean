import Borcea.AngularProbe

namespace Borcea

theorem probePick_majorizes {L W c : ℝ} (hL : 0≤L) (hW : 0≤W) (hc : c≤1) :
    L*c+W*(1-c^2)≤probePick L W := by
  unfold probePick
  split_ifs with h
  · have hu : W*(1+c)≤L := by nlinarith only [h,mul_nonneg hW (sub_nonneg.mpr hc)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]
  · have hW' : 0<W := by linarith
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2*W*c-L)]

theorem probePick_attained {L W : ℝ} (hL : 0≤L) (hW : 0≤W) :
    ∃ c ∈ Set.Icc (0:ℝ) 1, probePick L W = L*c+W*(1-c^2) := by
  unfold probePick
  split_ifs with h
  · exact ⟨1,⟨by norm_num,le_rfl⟩,by ring⟩
  · have hW' : 0<W := by linarith
    refine ⟨L/(2*W),⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩,?_⟩
    field_simp
    ring

theorem probePick_mono {L₁ L₂ W₁ W₂ : ℝ} (hL : 0≤L₁) (hW : 0≤W₁)
    (hLL : L₁≤L₂) (hWW : W₁≤W₂) : probePick L₁ W₁ ≤ probePick L₂ W₂ := by
  obtain ⟨c,⟨hc,hc'⟩,he⟩ := probePick_attained hL hW
  rw [he]
  apply le_trans _ (probePick_majorizes (hL.trans hLL) (hW.trans hWW) hc')
  exact add_le_add (mul_le_mul_of_nonneg_right hLL hc)
    (mul_le_mul_of_nonneg_right hWW (by nlinarith only [pow_le_pow_left₀ hc hc' 2]))

theorem probePick_scale {L W k : ℝ} (hL : 0≤L) (hW : 0≤W) (hk : 0≤k) :
    probePick (k*L) (k*W)=k*probePick L W := by
  apply le_antisymm
  · obtain ⟨c,hc,h⟩ := probePick_attained (mul_nonneg hk hL) (mul_nonneg hk hW)
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left (probePick_majorizes hL hW hc.2) hk]
  · obtain ⟨c,hc,h⟩ := probePick_attained hL hW
    rw [h]
    nlinarith only [probePick_majorizes (mul_nonneg hk hL) (mul_nonneg hk hW) hc.2]

end Borcea


