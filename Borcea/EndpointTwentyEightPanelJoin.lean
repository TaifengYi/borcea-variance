import Borcea.EndpointTwentyEightPanelBank0
import Borcea.EndpointTwentyEightPanelBank1
namespace Borcea.TwentyEightPanels
theorem bounded_mass_cover {a X W : ℝ} (ha : 1/4≤a) (hA : a≤7/25)
    (wlo : (241/250)*299≤W) (whi : W≤1500) (eq : X=a^2*W) :
    ∃ b : Row, a≤b.au ∧ (b.au:ℝ)≤7/25 ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤X ∧ X≤b.xu ∧
      0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ a/8≤(b.prim:ℝ) ∧
      cost b false<85/100 ∧ cost b true<85/100 := by
  have bot (l : ℝ) (pl : 0≤l) (hl : l≤a) : (241/250)*299*l^2≤X := by
    rw [eq]; exact (mul_le_mul wlo (pow_le_pow_left₀ pl hl 2) (sq_nonneg _) (by linarith only [wlo])).trans_eq (by ring)
  have top (u : ℝ) (h : a≤u) : X≤1500*u^2 := by
    rw [eq]; rw [mul_comm _ W]; exact mul_le_mul whi (pow_le_pow_left₀ (by linarith only [ha]) h 2) (sq_nonneg _) (by norm_num)
  by_cases hm : a≤53/200
  · apply bank_0 ha hm
    · linarith only [bot (1/4) (by norm_num) ha]
    · linarith only [top (53/200) hm]
  apply bank_1 (le_of_not_ge hm) hA
  · linarith only [bot (53/200) (by norm_num) (le_of_not_ge hm)]
  · linarith only [top (7/25) hA]
end Borcea.TwentyEightPanels
