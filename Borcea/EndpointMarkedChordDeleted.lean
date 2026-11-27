import Borcea.EndpointMarkedChordDeficit
import Borcea.EndpointMiddleAdjointSignedCells

namespace Borcea
open Set MeasureTheory BorceaVariance

theorem erased_segment_deficit_sharp {m : ℕ} (q : Fin m→ℂ) (k : Fin m) (hq : ∀j,‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) {δ : ℝ} (hmean : ∑j,‖1-(u:ℂ)*q j‖≤m-δ) :
    ‖∏j ∈ Finset.univ.erase k,(1-(u:ℂ)*q j)‖≤Real.exp (-(u^2*(∑j,‖q j‖^2)-2*u*∑j,(q j).re)/(2*(1+u))-(1+2/(2*(1+u)))*δ+3/2) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  have hmax j : f j≤1+u := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    exact add_le_add_right (mul_le_of_le_one_right hu (hq j)) _
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  let R := 2*(1+u)
  have hr : 0<R := by dsimp [R]; positivity
  have diff j : f j-1-(f j-1)^2/R = (1+2/R)*(f j-1)-(u^2*‖q j‖^2-2*u*(q j).re)/R := by
    apply (mul_right_cancel₀ hr.ne')
    field_simp
    linarith only [sq j]
  have hn (j : Fin m) : 0≤f j := norm_nonneg _
  have low : -(3/2)≤f k-1-(f k-1)^2/R := by
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [sub_mul,div_mul_cancel₀ _ hr.ne']
    dsimp only [R] at *
    nlinarith only [mul_nonneg (hn k) (by linarith only [hmax k,hu] : 0≤2*(1+u)+2-f k),hu]
  have hp := Finset.prod_le_prod (s:=Finset.univ.erase k) (fun j _ => norm_nonneg (1-(u:ℂ)*q j))
    (fun j _ => reciprocal_factor_penalty (show 1≤1+u by linarith) (norm_nonneg _) (hmax j))
  rw [norm_prod]
  apply hp.trans
  rw [←Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have erase := Finset.sum_erase_add Finset.univ (fun j=>f j-1-(f j-1)^2/R) (Finset.mem_univ k)
  have total : (∑j,(f j-1-(f j-1)^2/R))≤ -(u^2*(∑j,‖q j‖^2)-2*u*∑j,(q j).re)/R-(1+2/R)*δ := by
    simp only [diff,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change ∑j,f j≤(m:ℝ)-δ at hmean
    have hh := mul_le_mul_of_nonneg_left (show (∑j,f j)-(m:ℝ)≤ -δ by linarith only [hmean])
      (show 0≤2/R by positivity)
    rw [neg_div]
    nlinarith only [hh,hmean]
  change (∑j ∈ Finset.univ.erase k,(f j-1-(f j-1)^2/R))≤_
  linarith only [erase,total,low]




theorem marked_chord_deleted {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a t : ℝ} (ha : 0≤a) (ht : 0≤t) (ht1 : t≤1) (endBudget : (∑j,‖1-(a:ℂ)*q j‖)≤m)
    (drift0 : 0≤∑j,(q j).re) (moderate : 6*(∑j,(q j).re)≤a*(∑j,‖q j‖^2)) :
    let u := a*t
    let W := ∑j,‖q j‖^2
    directMajorant q u 1≤W*((9/2)*Real.exp (-(u^2*W)/(3*(1+u)))) := by
  intro u W
  let R := ∑j,(q j).re
  let δ := u*(1-t)*R/(1+u)
  have hu : 0≤u := mul_nonneg ha ht
  have h1 : 0<1+u := by linarith only [hu]
  have hδ : 0≤δ := div_nonneg (mul_nonneg (mul_nonneg hu (sub_nonneg.mpr ht1)) drift0) h1.le
  have budget := marked_chord_factor_budget q hq ha ht ht1 endBudget
  change u*(1-t)*R≤(1+u)*((m:ℝ)-∑j,‖1-(u:ℂ)*q j‖) at budget
  have hh := (div_le_iff₀ h1).mpr (budget.trans_eq (mul_comm _ _))
  change δ≤(m:ℝ)-∑j,‖1-(u:ℂ)*q j‖ at hh
  have ex : -(u^2*W-2*u*R)/(2*(1+u))-δ≤ -(u^2*W)/(3*(1+u)) := by
    dsimp only [δ];field_simp
    change 6*R≤a*W at moderate
    dsimp only [u] at *
    nlinarith only [mul_le_mul_of_nonneg_right moderate (mul_nonneg ha (sq_nonneg t))]
  have e45 : Real.exp (3/2:ℝ)≤9/2 := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [←Real.exp_nat_mul]
    norm_num
    have e := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9] : Real.exp 1≤68/25) 3
    rw [←Real.exp_nat_mul] at e
    norm_num at e;linarith only [e]
  have pt k : ‖∏j ∈ Finset.univ.erase k,(1-(u:ℂ)*q j)‖≤9/2*Real.exp (-(u^2*W)/(3*(1+u))) := by
    have h := erased_segment_deficit_sharp q k hq hu (δ:=δ) (by linarith only [hh])
    rw [Real.exp_add] at h
    change _≤Real.exp (-(u^2*W-2*u*R)/(2*(1+u))-(1+2/(2*(1+u)))*δ)*Real.exp (3/2) at h
    have penalty : δ≤(1+2/(2*(1+u)))*δ := by
      nlinarith only [mul_nonneg (show 0≤2/(2*(1+u)) by positivity) hδ]
    exact h.trans ((mul_le_mul (Real.exp_le_exp.mpr ((sub_le_sub_left penalty _).trans ex))
      e45 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun k _=>mul_le_mul_of_nonneg_left (pt k) (sq_nonneg ‖q k‖)
  rw [←Finset.sum_mul] at h
  simpa only [norm_prod,W] using h

end Borcea
