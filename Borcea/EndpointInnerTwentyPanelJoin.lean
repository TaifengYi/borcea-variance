import Borcea.EndpointInnerTwentyPanelBank0
import Borcea.EndpointInnerTwentyPanelBank1
import Borcea.EndpointInnerTwentyPanelBank2
import Borcea.EndpointInnerTwentyPanelBank3
import Borcea.EndpointInnerTwentyPanelBank4
import Borcea.EndpointInnerTwentyPanelBank5
import Borcea.EndpointInnerTwentyPanelBank6
import Borcea.EndpointInnerTwentyPanelBank7
namespace Borcea.InnerTwentyPanels

theorem bounded_mass_cover {a X W : ℝ} (hlo : 4/25≤a) (hhi : a≤1/5)
    (hW : (7176/25)≤W) (hX : X=a^2*W) (xlo : 1242/125≤X)
    (inner : a≤9/50 → 1272/125≤X) (xhi : X≤46) (innerHi : a≤9/50 → X≤36) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤X ∧
      X≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  have floor (l : ℝ) (l0 : 0≤l) (h : l≤a) : (7176/25)*l^2≤X := by
    rw [hX]; exact (mul_le_mul hW (pow_le_pow_left₀ l0 h 2) (sq_nonneg l) (by linarith only [hW])).trans_eq (by ring)
  by_cases a0 : a≤(33/200)
  · apply cover_0 hlo a0
    · exact inner (by linarith only [a0])
    · exact innerHi (by linarith only [a0])
  by_cases a1 : a≤(17/100)
  · apply cover_1 (le_of_not_ge a0) a1
    · exact inner (by linarith only [a1])
    · exact innerHi (by linarith only [a1])
  by_cases a2 : a≤(7/40)
  · apply cover_2 (le_of_not_ge a1) a2
    · exact inner (by linarith only [a2])
    · exact innerHi (by linarith only [a2])
  by_cases a3 : a≤(9/50)
  · apply cover_3 (le_of_not_ge a2) a3
    · exact inner (by linarith only [a3])
    · exact innerHi (by linarith only [a3])
  by_cases a4 : a≤(37/200)
  · apply cover_4 (le_of_not_ge a3) a4
    · exact xlo
    · exact xhi
  by_cases a5 : a≤(19/100)
  · apply cover_5 (le_of_not_ge a4) a5
    · exact xlo
    · exact xhi
  by_cases a6 : a≤(39/200)
  · apply cover_6 (le_of_not_ge a5) a6
    · have q := floor (19/100) (by norm_num) (le_of_not_ge a5)
      linarith only [q]
    · exact xhi
  apply cover_7 (le_of_not_ge a6) hhi
  · have q := floor (39/200) (by norm_num) (le_of_not_ge a6)
    linarith only [q]
  · exact xhi

end Borcea.InnerTwentyPanels
