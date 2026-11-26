import Borcea.CentroidSignedScore
import Borcea.FiniteRadial

namespace Borcea.FiniteExclusions
open BorceaVariance

/-- A log-product upper bound and the average reciprocal energy bound each
individual critical distance. This remains available when m(1-s) exceeds one. -/
theorem log_slack_distance {m : ℕ} (hm : 0<m) (a : ℝ) (ζ : Fin m → ℂ)
    (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) {D S B : ℝ}
    (hlog : Real.log (∏ j, ‖(a:ℂ)-ζ j‖) ≤ D) (hs : secondMoment (reciprocalFamily a ζ)≤S)
    (ht : 0<1-(D-(m:ℝ)*(1-S)/2+1/2)/64) (hB : 0<B)
    (hb : 1≤B*(1-(D-(m:ℝ)*(1-S)/2+1/2)/64)^64) :
    ∀ j, ‖(a:ℂ)-ζ j‖≤B := by
  let d j := ‖(a:ℂ)-ζ j‖
  let q := reciprocalFamily a ζ
  let x := D-(m:ℝ)*(1-S)/2+1/2
  have hdp j : 0<d j := zero_lt_one.trans_le (hf j)
  have hq j : ‖q j‖ = (d j)⁻¹ := norm_inv _
  have slack j : 0≤Real.log (d j)-(1-‖q j‖^2)/2 := by
    have h := Real.one_sub_inv_le_log_of_pos (pow_pos (hdp j) 2)
    rw [Real.log_pow,← inv_pow,← hq j] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have logs : (∑ j,Real.log (d j))≤D := by
    rwa [← Real.log_prod (fun j _ => (hdp j).ne')]
  have total : ∑ j,(Real.log (d j)-(1-‖q j‖^2)/2)≤D-(m:ℝ)*(1-S)/2 := by
    rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
      sum_sq_eq_card_mul_secondMoment hm q]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith only [logs,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : (0:ℝ)≤m)]
  have ne := pow_le_pow_left₀ ht.le
    (show 1-x/64≤Real.exp (-x/64) by linarith [Real.add_one_le_exp (-x/64)]) 64
  rw [← Real.exp_nat_mul,show ((64:ℕ):ℝ)*(-x/64) = -x by ring,Real.exp_neg] at ne
  have hB' := hb.trans (mul_le_mul_of_nonneg_left ne hB.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at hB'
  intro j
  have hj := (Finset.single_le_sum (fun j _ => slack j) (Finset.mem_univ j)).trans total
  have he : Real.log (d j)≤x := by dsimp only [x]; linarith only [hj,sq_nonneg ‖q j‖]
  exact ((Real.log_le_iff_le_exp (hdp j)).mp he).trans hB'

/-- The largest critical distance converts a lower reciprocal second moment
into an upper centered critical second moment. -/
theorem distance_variance_cap {m : ℕ} (hm : 0<m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑ j,ζ j=0) (hf : ∀ j,1≤‖(a:ℂ)-ζ j‖) {B l : ℝ}
    (hB : ∀ j,‖(a:ℂ)-ζ j‖≤B) (hl : l≤secondMoment (reciprocalFamily a ζ)) :
    secondMoment ζ ≤ 1+B^2*(1-l)-a^2 := by
  let q := reciprocalFamily a ζ
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have point j : ‖(a:ℂ)-ζ j‖^2≤1+B^2*(1-‖q j‖^2) := by
    let d := ‖(a:ℂ)-ζ j‖
    have dp : 0<d := zero_lt_one.trans_le (hf j)
    have hq : ‖q j‖=d⁻¹ := norm_inv _
    have f : 0≤1-‖q j‖^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hq.trans_le (inv_le_one_of_one_le₀ (hf j))) 2
      linarith
    have e : d^2*(1-‖q j‖^2)=d^2-1 := by rw [hq]; field_simp [dp.ne']
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le (hB j) 2) f
    change d^2≤_; linarith
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => point j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    sum_sq_eq_card_mul_secondMoment hm q] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have energy := centered_shift_energy hm ζ hc a
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hmp.le) (sq_nonneg B)
  apply (mul_le_mul_iff_right₀ hmp).mp
  nlinarith only [h,energy,hh]

end Borcea.FiniteExclusions
