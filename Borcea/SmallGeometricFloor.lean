import Borcea.LowDegreeRealFloors
import Borcea.LowDegreeReciprocalLoss

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions

def improveGeometric (b : Cell) (V R : ℚ) : ℚ :=
  let L := b.a.lo^2+b.r.lo^2-max 0 (b.a.hi^2+V-1)*(1-b.s.lo)
  let H := 1+b.a.lo^2*b.r.lo^2-V*(b.s.hi-b.r.lo^2)
  let v := max L H/(2*b.a.hi)
  if 0≤b.a.lo ∧ 0≤b.r.lo ∧ 0<b.a.hi ∧ 0<v then max R v else R

theorem improveGeometric_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Cell)
    (hw : w.inCell b) {V R : ℚ} (hV : secondMoment w.critical≤(V:ℝ)) (hR : (R:ℝ)≤(mean w.q).re) :
    (improveGeometric b V R:ℝ)≤(mean w.q).re := by
  dsimp only [improveGeometric]
  split
  · rename_i ok
    obtain ⟨al,rl,ah,vpos⟩ := ok
    rw [Rat.cast_max]
    apply max_le hR
    apply w.realFloor_geometric hm b hw hV (by exact_mod_cast al) (by exact_mod_cast rl)
      (by exact_mod_cast ah) (Rat.cast_pos.mpr vpos)
    push_cast
    have den : 2*(b.a.hi:ℝ)≠0 := (mul_pos (by norm_num) (Rat.cast_pos.mpr ah)).ne'
    rw [mul_div_cancel₀ _ den]
    rcases le_total ((b.a.lo:ℝ)^2+(b.r.lo:ℝ)^2-max 0 ((b.a.hi:ℝ)^2+V-1)*(1-(b.s.lo:ℝ)))
      (1+(b.a.lo:ℝ)^2*(b.r.lo:ℝ)^2-(V:ℝ)*((b.s.hi:ℝ)-(b.r.lo:ℝ)^2)) with le|le
    · exact Or.inr (by rw [max_eq_right le])
    · exact Or.inl (by rw [max_eq_left le])
  · exact hR

def improveRadial (m : ℕ) (b : Cell) (R : ℚ) : ℚ :=
  let t := 1-(m:ℚ)*(1-b.s.lo)
  let v := QuadraticTangZhang.roundedSqrtLower (2^40) t
  if 0<t ∧ 0<v then max R (b.a.lo-(1-b.s.lo)/v) else R

theorem improveRadial_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Cell) (hw : w.inCell b)
    {R : ℚ} (hR : (R:ℝ)≤(mean w.q).re) : (improveRadial m b R:ℝ)≤(mean w.q).re := by
  dsimp only [improveRadial]
  split
  · rename_i ok
    obtain ⟨tpos,vpos⟩ := ok
    have v2 := QuadraticTangZhang.roundedSqrtLower_sq (by decide : 0<2^40) tpos.le
    rw [Rat.cast_max]
    apply max_le hR
    push_cast
    exact w.realFloor_radial hm b hw (Rat.cast_pos.mpr vpos) (by exact_mod_cast v2)
  · exact hR

end Borcea.LowDegreeCover
