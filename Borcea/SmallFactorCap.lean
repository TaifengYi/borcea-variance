import Borcea.LowDegreeQuadrature
import Borcea.CentroidFactorGap
import Borcea.UniformMomentFactor
import Borcea.LowDegreeCriticalBudget

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions

private theorem cost_le {n : ℕ} (hn : 0<n) (z : Fin n → ℂ) (c : ℂ)
    (hc : ∑j,‖z j-c‖^(17/10:ℝ)≤n) : ∑j,‖z j-c‖^(33/20:ℝ)≤n := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin n => (n:ℝ)⁻¹)
    (fun j => ‖z j-c‖^(33/20:ℝ)) (by intros; positivity) (by simp [nsmul_eq_mul,hp.ne'])
    (by intros; positivity) (by norm_num : (1:ℝ)≤34/33)
  simp only [← Real.rpow_mul (norm_nonneg _),show (33/20:ℝ)*(34/33)=17/10 by norm_num,
    ← div_eq_inv_mul,← Finset.sum_div] at h
  by_contra! hbad
  have large := Real.one_lt_rpow ((one_lt_div hp).mpr hbad) (by norm_num : (0:ℝ)<34/33)
  exact large.not_ge (h.trans ((div_le_one hp).mpr hc))

def smallGap (b : Box) : ℚ := 1-b.al^2*b.sl/(4*b.al+2)

theorem Configuration.smallGap_sound {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (b : Cell) (hw : w.inCell b) (al : 0≤b.box.al) (sl : 0≤b.box.sl) :
    factorMean w.q w.a 1 ≤ (smallGap b.box:ℝ) := by
  have h := physical_centroid_factor_gap hm w.z c hz (cost_le (by omega) w.z c hc)
    w.a w.nonneg w.critical w.enumeration (fun j=>(w.far j).le)
  change w.a^2*secondMoment w.q≤(4*w.a+2)*(1-factorMean w.q w.a 1) at h
  have hb := Cell.box_contains hw
  have lo : (0:ℝ)≤b.box.al := by exact_mod_cast al
  have ls : (0:ℝ)≤b.box.sl := by exact_mod_cast sl
  have hden : 0<4*w.a+2 := by linarith only [w.nonneg]
  have den : 0<4*(b.box.al:ℝ)+2 := by linarith only [lo]
  have f : (b.box.al:ℝ)^2/(4*(b.box.al:ℝ)+2)≤w.a^2/(4*w.a+2) := by
    apply (div_le_div_iff₀ den hden).mpr
    nlinarith only [pow_le_pow_left₀ lo hb.1 2,
      mul_nonneg (mul_nonneg w.nonneg lo) (sub_nonneg.mpr hb.1)]
  have cross := mul_le_mul f hb.2.2.2.2.1 ls (div_nonneg (sq_nonneg _) hden.le)
  have small : (b.box.al:ℝ)^2*(b.box.sl:ℝ)/(4*(b.box.al:ℝ)+2) ≤
      w.a^2*secondMoment w.q/(4*w.a+2) := by simpa only [div_mul_eq_mul_div] using cross
  have maxBound := (div_le_iff₀ hden).mpr (by linarith only [h] :
      w.a^2*secondMoment w.q ≤ (1-factorMean w.q w.a 1)*(4*w.a+2))
  unfold smallGap
  push_cast
  linarith only [small,maxBound]

def smallFactor (m : ℕ) (b : Box) (V H proposal : ℚ) : ℚ :=
  let base := min (ProjectedQuadrature.kappa V H b.sh) (smallGap b)
  if 0≤proposal ∧ 0≤b.sh ∧ (criticalBudget m false)^7*b.sh^4≤proposal^11 then
    min base proposal else base

theorem Configuration.smallFactor_sound {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (b : Cell) (hw : w.inCell b) (al : 0≤b.box.al) (sl : 0≤b.box.sl)
    (floor : 1≤(∑j,‖w.z j‖^2)/((m:ℝ)+1)) {V H : ℚ}
    (hV : secondMoment w.critical≤V) (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q)
    (proposal : ℚ) : factorMean w.q w.a 1≤(smallFactor m b.box V H proposal:ℝ) := by
  have hb := Cell.box_contains hw
  have base := le_min (ProjectedQuadrature.kappa_sound hm w hV hb.2.2.2.2.2 hH) (w.smallGap_sound hm hz c hc b hw al sl)
  unfold smallFactor
  split
  · rename_i ok
    obtain ⟨hp,_,hpow⟩ := ok
    simp only [Rat.cast_min]
    refine le_min base ?_
    apply (pow_le_pow_iff_left₀ (factorMean_nonneg _ _ _) (by exact_mod_cast hp) (by decide : (11:ℕ)≠0)).mp
    have cap := criticalBudget_sound hm floor false
    have pow := w.factor_pow_eleven hm hz c hc cap
    have cap0 : 0≤(criticalBudget m false:ℝ) := by
      have budget := seventeenTenths_criticalSharp (by omega : 2≤m+1) w.z c hz hc
      rw [← w.enumeration] at budget
      simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
        Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at budget
      exact (by positivity : 0≤(∑j,‖w.critical j‖^(11/7:ℝ))/(m:ℝ)).trans (budget.trans cap)
    exact pow.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (QuadraticTangZhang.secondMoment_nonneg _) hb.2.2.2.2.2 4) (pow_nonneg cap0 7)).trans
      (by exact_mod_cast hpow))
  · simpa only [Rat.cast_min] using base

end Borcea.LowDegreeCover
