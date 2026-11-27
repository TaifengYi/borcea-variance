import Borcea.EndpointTenthFockCell
import Borcea.EndpointTenthFockReplay

namespace Borcea.TenthFockCells
open FiniteCells

theorem gaussian_panel {M j t : ℝ} (w : TenthFockReplay M j) {X J T : Itv}
    (hm : X.Contains M) (hj : J.Contains j) (ht : T.Contains t) (hX0 : 0<X.lo)
    (hJ0 : 0≤J.lo) (hT0 : 0≤T.lo) (hT1 : T.hi≤1) :
    w.f t≤(gaussian X J T:ℝ) := by
  have hXL : 0≤(X.lo:ℝ) := (Rat.cast_pos.mpr hX0).le
  have hJL : 0≤(J.lo:ℝ) := Rat.cast_nonneg.mpr hJ0
  have hTL : 0≤(T.lo:ℝ) := Rat.cast_nonneg.mpr hT0
  have hTU : (T.hi:ℝ)≤1 := by exact_mod_cast hT1
  have ht0 := hTL.trans ht.1
  have ht1 := ht.2.trans hTU
  have hm0 := hXL.trans hm.1
  have hj0 := hJL.trans hj.1
  have hc : (chord X J T:ℝ) ≤ M*(413/1000*j*t*(1-t)) := by
    simp only [chord,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_sub]
    exact mul_le_mul hm.1
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hj.1 (by norm_num))
        ht.1 hTL (by positivity)) (sub_le_sub_left ht.2 _) (sub_nonneg.mpr hTU) (by positivity))
      (by positivity) hm0
  let q := (QuarticEndpoint.I.mul (QuarticEndpoint.I.sub (QuarticEndpoint.I.pt (495/1000)) J)
    (QuarticEndpoint.I.sq T)).lo
  let g := (realDrift J).lo*T.lo+q-T.hi^3/27
  have hq : (q:ℝ)≤(495/1000-j)*t^2 := by
    have hp : (QuarticEndpoint.I.pt (495/1000)).Contains (495/1000:ℝ) := by
      simpa using QuarticEndpoint.I.pt_mem (495/1000)
    exact (QuarticEndpoint.I.mul_mem (QuarticEndpoint.I.sub_mem hp hj) (QuarticEndpoint.I.sq_mem ht)).1
  have hρ : ((realDrift J).lo:ℝ)≤w.ρ := by
    simp only [realDrift,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right hj.1 (by norm_num)).trans w.real_lower
  have hρ0 : 0≤w.ρ := (mul_nonneg hj0 (by norm_num)).trans w.real_lower
  have hg : (g:ℝ)≤w.ρ*t+(495/1000-j)*t^2-t^3/27 := by
    simp only [g,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat]
    nlinarith only [hq,mul_le_mul hρ ht.1 hTL hρ0,pow_le_pow_left₀ ht0 ht.2 3]
  have hl : (cubic X J T:ℝ)≤M*(g:ℝ) := by
    change ((min (X.lo*g) (X.hi*g):ℚ):ℝ)≤_
    simp only [Rat.cast_min,Rat.cast_mul]
    by_cases h : 0≤(g:ℝ)
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hm.1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hm.2 (le_of_not_ge h))
  have hphase := hl.trans (mul_le_mul_of_nonneg_left hg hm0)
  have hmax : w.f t≤Real.exp ((-max (chord X J T) (cubic X J T):ℚ):ℝ) := by
    simp only [Rat.cast_neg,Rat.cast_max]
    rcases le_total (chord X J T:ℝ) (cubic X J T:ℝ) with h|h
    · rw [max_eq_right h]
      exact (w.cubic t ⟨ht0,ht1⟩).trans (Real.exp_le_exp.mpr (neg_le_neg hphase))
    · rw [max_eq_left h]
      exact (w.chord t ⟨ht0,ht1⟩).trans (Real.exp_le_exp.mpr (neg_le_neg hc))
  have hch0 : 0≤chord X J T := by
    dsimp [chord]
    exact mul_nonneg hX0.le
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ0) hT0) (sub_nonneg.mpr hT1))
  exact hmax.trans (expUpper_sound _ (by linarith only [le_max_left (chord X J T) (cubic X J T),hch0]))

end Borcea.TenthFockCells

