import Borcea.EndpointQuarterPanelBank0
import Borcea.EndpointQuarterPanelBank1
import Borcea.EndpointQuarterPanelBank2
import Borcea.EndpointQuarterPanelBank3
import Borcea.EndpointQuarterPanelBank4
namespace Borcea.QuarterPanels

theorem bounded_mass_cover {a X W : ℝ} (ha : 1/5≤a) (hA : a≤1/4)
    (wlo : (243/250)*299≤W) (whi : W≤1500) (eq : X=a^2*W) :
    ∃ b : Row, a≤b.au ∧ (b.au:ℝ)≤1/4 ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤X ∧ X≤b.xu ∧
      0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧
      (a^2*(68/25)/(1+a)≤(b.prim:ℝ) ∨ 6/25≤a ∧ 13/200≤(b.prim:ℝ)) ∧
      cost b false<85/100 ∧ cost b true<85/100 := by
  have bot (l : ℝ) (pl : 0≤l) (hl : l≤a) : (243/250)*299*l^2≤X := by
    rw [eq]; exact (mul_le_mul wlo (pow_le_pow_left₀ pl hl 2) (sq_nonneg _) (by linarith only [wlo])).trans_eq (by ring)
  have top (u : ℝ) (h : a≤u) : X≤1500*u^2 := by
    rw [eq]; rw [mul_comm _ W]; exact mul_le_mul whi (pow_le_pow_left₀ (by linarith only [ha]) h 2) (sq_nonneg _) (by norm_num)
  by_cases h0 : a≤(17/80)
  · apply bank_0 ha h0
    <;> first | linarith only [bot (1/5) (by norm_num) ha] | linarith only [top (17/80) h0]
  by_cases h1 : a≤(9/40)
  · apply bank_1 (le_of_not_ge h0) h1
    <;> first | linarith only [bot (17/80) (by norm_num) (le_of_not_ge h0)] | linarith only [top (9/40) h1]
  by_cases h2 : a≤(47/200)
  · apply bank_2 (le_of_not_ge h1) h2
    <;> first | linarith only [bot (9/40) (by norm_num) (le_of_not_ge h1)] | linarith only [top (47/200) h2]
  by_cases h3 : a≤(6/25)
  · apply bank_3 (le_of_not_ge h2) h3
    <;> first | linarith only [bot (47/200) (by norm_num) (le_of_not_ge h2)] | linarith only [top (6/25) h3]
  apply bank_4 (le_of_not_ge h3) hA
    <;> first | linarith only [bot (6/25) (by norm_num) (le_of_not_ge h3)] | linarith only [top (1/4) hA]

end Borcea.QuarterPanels
