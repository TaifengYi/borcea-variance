import Borcea.UniformMomentFactor
import Borcea.LowDegreeReciprocalLoss

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteExclusions

theorem Configuration.scatter_upper {m : ℕ} (hm : 0<m) (w : Configuration m)
    {sh logS J : ℝ} (hs : secondMoment w.q≤sh) (hslog : Real.log sh≤logS) (hJ : w.meanLog≤J) :
    ReciprocalLoss.scatter w.q ≤ (m:ℝ)*(2*sh*(logS+2*J)) := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hne (j : Fin m) : (w.a:ℂ)-w.critical j≠0 := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
  have sp := secondMoment_reciprocal_pos hm w.a w.critical hne
  change 0<secondMoment w.q at sp
  have lj := (div_le_iff₀ hp).mp hJ
  have ls := mul_le_mul_of_nonneg_left hslog hp.le
  have h := ReciprocalLoss.log_loss hm w hs
  have ub : ReciprocalLoss.scatter w.q/(2*secondMoment w.q) ≤ (m:ℝ)*(logS+2*J) := by
    linarith only [h, ls, lj]
  have sc : 0≤ReciprocalLoss.scatter w.q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have up0 : 0≤(m:ℝ)*(logS+2*J) := (div_nonneg sc (by positivity)).trans ub
  have bound := ((div_le_iff₀ (by positivity : 0<2*secondMoment w.q)).mp ub).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2)) up0)
  linarith only [bound]

/-- A small logarithmic deficit forces the signed reciprocal mean close
to the real number given by the mark times the second moment. -/
theorem Configuration.scatter_distance {m : ℕ} (hm : 0<m) (w : Configuration m)
    {V D : ℝ} (hv : 0<V) (hV : secondMoment w.critical≤V)
    (hD : ReciprocalLoss.scatter w.q≤(m:ℝ)*D) :
    ‖mean w.q-(↑(w.a*secondMoment w.q):ℂ)‖^2 ≤ V*D := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have bound := reciprocal_radial_variance_lower hm w.a w.critical w.centered
    (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j))) hv hV
  change (m:ℝ)*_ / V ≤ ReciprocalLoss.scatter w.q at bound
  have scaled := (div_le_iff₀ hv).mp (bound.trans hD)
  apply (mul_le_mul_iff_right₀ hp).mp
  simpa [mul_assoc,mul_left_comm,mul_comm,Configuration.q] using scaled

private theorem norm_power_interpolated (x : ℝ) (hx : 0≤x) :
    x^(11/4:ℝ) ≤ (5/8)*x^2+(3/8)*x^4 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0:ℝ)≤5/8)
    (by norm_num : (0:ℝ)≤3/8) (sq_nonneg x) (pow_nonneg hx 4) (by norm_num)
  rw [← Real.rpow_natCast_mul hx,← Real.rpow_natCast_mul hx,← Real.rpow_add' hx (by norm_num)] at h
  norm_num at h
  exact h

theorem Configuration.holder_scatter {m : ℕ} (hm : 0<m) (w : Configuration m)
    {sh D T : ℝ} (hsh : secondMoment w.q≤sh) (hD : ReciprocalLoss.scatter w.q≤(m:ℝ)*D)
    (hT : (∑ j, ‖w.critical j‖^(11/7:ℝ))/(m:ℝ) ≤ T) :
    (factorMean w.q w.a 1)^11 ≤ T^7*((5/8)*sh+(3/8)*(sh^2+D))^4 := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  let s := secondMoment w.q
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg _
  have hsum : ∑j,‖w.q j‖^2=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm _
  have expand : (∑j,‖w.q j‖^4) = ReciprocalLoss.scatter w.q + (m:ℝ)*s^2 := by
    have identity (j : Fin m) : (‖w.q j‖^2-s)^2=‖w.q j‖^4-2*s*‖w.q j‖^2+s^2 := by ring
    simp only [ReciprocalLoss.scatter,←show s=secondMoment w.q from rfl,identity,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsum]
    ring
  have qest := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => norm_power_interpolated _ (norm_nonneg (w.q j)))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hsum,expand] at qest
  let B := (5/8)*sh+(3/8)*(sh^2+D)
  have hq : (∑j,‖w.q j‖^(11/4:ℝ)) ≤ (m:ℝ)*B := by
    have u := mul_le_mul_of_nonneg_left hsh hp.le
    have u2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsh 2) hp.le
    change (m:ℝ)*s≤_ at u
    dsimp only [B]
    linarith only [qest,hD,u,u2]
  have su : 0 ≤ (∑j,‖w.q j‖^(11/4:ℝ)) := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have sv : 0 ≤ (∑j,‖w.critical j‖^(11/7:ℝ)) := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have t0 := (div_nonneg sv hp.le).trans hT
  have b0 := nonneg_of_mul_nonneg_right (su.trans hq) hp
  have he (j : Fin m) : (1:ℂ)-(w.a:ℂ)*w.q j = -(w.critical j*w.q j) := by
    have id := reciprocal_product_identity w.a w.critical
      (fun k => norm_pos_iff.mp (zero_lt_one.trans (w.far k))) j
    dsimp only [Configuration.q]
    linear_combination id
  have inner := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (by constructor <;> norm_num : (11/7:ℝ).HolderConjugate (11/4))
    (fun (j : Fin m) _ => norm_nonneg (w.critical j)) (fun (j : Fin m) _ => norm_nonneg (w.q j))
  norm_num only [show (1/(11/7):ℝ)=7/11 by norm_num,show (1/(11/4):ℝ)=4/11 by norm_num] at inner
  have root1 := Real.rpow_le_rpow sv ((div_le_iff₀ hp).mp hT) (by norm_num : (0:ℝ)≤7/11)
  have root2 := Real.rpow_le_rpow su hq (by norm_num : (0:ℝ)≤4/11)
  have up := inner.trans (mul_le_mul root1 root2 (Real.rpow_nonneg su _) (by positivity))
  rw [Real.mul_rpow t0 hp.le,Real.mul_rpow hp.le b0] at up
  have scales : (m:ℝ)^(7/11:ℝ)*(m:ℝ)^(4/11:ℝ)=m := by rw [← Real.rpow_add hp]; norm_num
  have bound : factorMean w.q w.a 1 ≤ T^(7/11:ℝ)*B^(4/11:ℝ) := by
    unfold factorMean
    simp only [Complex.ofReal_one,mul_one,he,norm_neg,norm_mul]
    apply (div_le_iff₀ hp).mpr
    exact up.trans_eq (by linear_combination (T^(7/11:ℝ)*B^(4/11:ℝ))*scales)
  have h := pow_le_pow_left₀ (factorMean_nonneg _ _ _) bound 11
  rw [mul_pow,← Real.rpow_mul_natCast t0,← Real.rpow_mul_natCast b0] at h
  norm_num at h
  exact h

end Borcea.LowDegreeCover
