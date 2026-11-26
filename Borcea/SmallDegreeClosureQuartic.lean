import Borcea.SmallDegreeClosureCover

namespace Borcea.QuarticEndpoint.Grid

open Borcea.FiniteCells

def unitRegion : Region :=
  ⟨⟨⟨-unit,unit⟩,⟨0,unit⟩⟩,⟨⟨-unit,unit⟩,⟨-unit,unit⟩⟩⟩

/-- A cover of the integer grid yields the all-marks quartic theorem. -/
theorem degree_four_of_grid (h : Valid unitRegion) {p : ℝ} (hp : 5/3 ≤ p) :
    DegreeBound 4 p := by
  apply DegreeBound.mono (p:=5/3) _ (by norm_num) hp
  apply degree_four_of_symmetric_disk (by norm_num)
    (T := fun b c => 1+b.im^2+(2/3)*b.re^2+(2/3)*‖c‖^2)
    (by intros; simp) marked_of_enlarged_disk
  intro b c hb hc ho
  apply h b c _ hb hc ho
  have S : (0:ℝ) ≤ unit := by norm_num [unit]
  have realBounds (z : ℂ) (hz : ‖z‖≤1) : -1 ≤ z.re ∧ z.re ≤ 1 :=
    abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have imagBounds (z : ℂ) (hz : ‖z‖≤1) : -1 ≤ z.im ∧ z.im ≤ 1 :=
    abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have coord {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) :
      -(unit:ℝ) ≤ (unit:ℝ)*t ∧ (unit:ℝ)*t ≤ unit := by
    constructor
    · simpa using mul_le_mul_of_nonneg_left ht.1 S
    · simpa using mul_le_mul_of_nonneg_left ht.2 S
  have hbi : 0 ≤ (unit:ℝ)*b.im := mul_nonneg S ((abs_nonneg c.im).trans ho)
  unfold Region.Contains unitRegion I.CBox.Contains Rectangle.val Interval.Contains Box.val
  push_cast
  simp only [Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    zero_mul,add_zero,sub_zero]
  exact ⟨⟨coord (realBounds b hb),hbi,(coord (imagBounds b hb)).2⟩,
    coord (realBounds c hc),coord (imagBounds c hc)⟩

end Borcea.QuarticEndpoint.Grid
