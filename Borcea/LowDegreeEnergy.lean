import Borcea.LowDegreeCoverPhysical
import Borcea.FiniteBetaBox

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions Polynomial

def varianceBound (m : ℕ) (b : Box) (U : ℚ) : ℚ :=
  let global := ((m:ℚ)-1)/m*U
  if 0<1-(m:ℚ)*(1-b.sl) then min global (b.radialCap m) else global

theorem Configuration.mark_sq {m : ℕ} (w : Configuration m) (hc : ∑ i, w.z i=0)
    {U : ℝ} (hU : (∑ j, ‖w.z j‖^2)/((m:ℝ)+1) ≤ U) : w.a^2 ≤ (m:ℝ)*U := by
  let u : Fin m → ℂ := fun j => w.z (w.mark.succAbove j)
  have hsum : (∑ j, u j) = -(w.a:ℂ) := by
    rw [Fin.sum_univ_succAbove w.z w.mark,w.atMark] at hc
    dsimp [u]
    linear_combination hc
  have hsq : (∑ j, ‖w.z j‖^2) = w.a^2 + ∑ j, ‖u j‖^2 := by
    rw [Fin.sum_univ_succAbove (fun j => ‖w.z j‖^2) w.mark,w.atMark]
    simp [u,Complex.norm_real,Real.norm_of_nonneg w.nonneg]
  have hcs := complex_cauchy Finset.univ u (fun _ => 1)
  simp only [mul_one,norm_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,hsum,norm_neg,Complex.norm_real,Real.norm_of_nonneg w.nonneg] at hcs
  have hn : 0<(m:ℝ)+1 := by positivity
  have hule := (div_le_iff₀ hn).mp hU
  rw [hsq] at hule
  apply (mul_le_mul_iff_left₀ hn).mp
  nlinarith only [hcs,mul_le_mul_of_nonneg_left hule (Nat.cast_nonneg m : (0:ℝ)≤m)]

theorem Configuration.varianceBound_sound {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑ j, w.z j=0) (c : Cell) (hw : w.inCell c) (hal : 0≤c.box.al) {U : ℚ}
    (hU : (∑ j, ‖w.z j‖^2)/((m:ℝ)+1) ≤ U) :
    secondMoment w.critical ≤ (varianceBound m c.box U : ℝ) := by
  have hcent : (rootPoly w.z).roots.sum = 0 := by
    simpa only [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn]
  have h := critical_quadratic_gap (n:=m+1) (by omega : 2≤m+1) w.z hcent
  rw [rootPoly_roots_eq,← w.enumeration] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  rw [sum_sq_eq_card_mul_secondMoment hm,mul_div_cancel_left₀ _ hmR.ne'] at h
  have hg : secondMoment w.critical ≤ ((((m:ℚ)-1)/m*U:ℚ):ℝ) := by
    push_cast
    have hfac : 0≤((m:ℝ)-1)/m := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) hmR.le
    apply h.trans (le_trans _ (mul_le_mul_of_nonneg_left hU hfac))
    apply le_of_eq
    field_simp
  unfold varianceBound
  split_ifs with hpos
  · rw [Rat.cast_min]
    refine le_min hg ?_
    have hb := Cell.box_contains hw
    have hr := radial_variance_cap hm w.a w.critical w.centered (fun j => (w.far j).le)
      c.box.sl hb.2.2.2.2.1 (by exact_mod_cast hpos)
    simp only [Box.radialCap,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_mul,
      Rat.cast_natCast,Rat.cast_pow]
    linarith only [hr,pow_le_pow_left₀ (by exact_mod_cast hal : 0≤(c.box.al:ℝ)) hb.1 2]
  · exact hg

end Borcea.LowDegreeCover
