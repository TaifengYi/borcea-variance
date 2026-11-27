import Borcea.EndpointMiddlePositiveChord

namespace Borcea
open BorceaVariance MeasureTheory Set

private theorem middle_positive_factor_twelve {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R X C : ℝ} (hu : 0≤u) (hu1 : u≤1/2) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W)
    (hX : 0<X) (hx2 : X^2=W) (hux : u*X≤14) (hR0 : 120≤R)
    (hRx : 6/5*X≤R) (hC : C≤17/50) :
    ‖∏j,(1-(u:ℂ)*q j)‖ ≤ Real.exp (-(9/8*X+2)*u) := by
  have hpos : 0<1-u := by linarith
  have hw : 0≤W := hW ▸ Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  have he := endpoint_signed_cubic_product q hq hu (by linarith : u<1)
  have hQ : (1-2*C)*W ≤ ∑j,(q j^2).re := by
    have eq (j : Fin m) : (q j^2).re=‖q j‖^2-2*(q j).im^2 := by
      rw [pow_two,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring
    simp only [eq,Finset.sum_sub_distrib,←Finset.mul_sum,hW]
    nlinarith only [hJ]
  have h₃ : -W ≤ ∑j,(q j^3).re := by
    have h (j : Fin m) : -‖q j‖^2≤(q j^3).re := by
      have h1 := Complex.re_le_norm (-(q j^3))
      rw [Complex.neg_re,norm_neg,norm_pow] at h1
      linarith only [h1,pow_le_pow_of_le_one (norm_nonneg (q j)) (hq j) (by decide : 2≤3)]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
    simpa only [Finset.sum_neg_distrib,hW] using hh
  have h4 : u^4/(4*(1-u))≤1/4*u^3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu1 (pow_nonneg hu 3),pow_nonneg hu 3]
  rw [hW,hR] at he
  let B := 7/12*u+C-1/2
  have hl : Real.log ‖∏j,(1-(u:ℂ)*q j)‖ ≤ -R*u+B*W*u^2 := by
    dsimp only [B]
    nlinarith only [he,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hu 3),mul_le_mul_of_nonneg_right h4 hw,
      mul_nonneg (pow_nonneg hu 3) hw]
  have hEff : 9/8*X+2 ≤ R-B*W*u := by
    by_cases hB : B≤0
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hB (mul_nonneg hw hu),hRx,hR0]
    · have he1 : W*u≤14*X := by nlinarith only [mul_le_mul_of_nonneg_right hux hX.le,congrArg (fun x : ℝ => u*x) hx2]
      have hBX : B*(14*X)≤(343/360)*R+(C-1/2)*14*X := by
        dsimp only [B]; nlinarith only [hux,hR0]
      nlinarith only [hBX,mul_le_mul_of_nonneg_left he1 (le_of_not_ge hB),hR0,hRx,
        mul_le_mul_of_nonneg_right hC hX.le,hX.le]
  by_cases hz : ‖∏j,(1-(u:ℂ)*q j)‖=0
  · rw [hz]; positivity
  · apply (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
    nlinarith only [hl,mul_le_mul_of_nonneg_right hEff hu]

private theorem middle_positive_point_twelve {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R X C : ℝ} (hu : 0≤u) (hub : u≤1/2) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W)
    (hX : 0<X) (hx2 : X^2=W) (hux : u*X≤14) (hR0 : 120≤R)
    (hRx : 6/5*X≤R) (hC : C≤17/50) : directMajorant q u 1 ≤ W*Real.exp (-(9/8*X)*u) := by
  let F j := ‖1-(u:ℂ)*q j‖
  have hm j : 1-u≤F j := by
    have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at h
    dsimp only [F]
    linarith only [h,mul_le_of_le_one_right hu (hq j)]
  have hpos : 0<1-u := by linarith only [hub]
  have hnum : 1 ≤ (1-u)*Real.exp (2*u) := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u)) hpos.le,
      mul_le_mul_of_nonneg_right hub hu]
  have hp := middle_positive_factor_twelve q hq hu hub hW hR hJ hX hx2 hux hR0 hRx hC
  rw [norm_prod] at hp
  have hd j : ∏ k ∈ Finset.univ.erase j, F k ≤ Real.exp (-(9/8*X)*u) := by
    let P := ∏ k ∈ Finset.univ.erase j, F k
    have hP : 0≤P := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have he := Finset.prod_erase_mul Finset.univ F (Finset.mem_univ j)
    change (∏i,F i) ≤ _ at hp
    rw [←he] at hp
    have hprod : P * (1-u) ≤ Real.exp (-(9/8*X+2)*u) :=
      (mul_le_mul_of_nonneg_left (hm j) hP).trans hp
    have hh := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (2*u))
    rw [←Real.exp_add] at hh
    change P ≤ _
    apply le_trans _ (hh.trans_eq (congrArg Real.exp (by ring : -(9/8*X+2)*u+2*u=-(9/8*X)*u)))
    nlinarith only [mul_le_mul_of_nonneg_left hnum hP]
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (hd j) (sq_nonneg ‖q j‖)
  rw [←Finset.sum_mul,hW] at h
  exact h

theorem middle_positive_short_twelve {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {b W R X C : ℝ} (hb : 0≤b) (hb1 : b≤1/2) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W)
    (hX : 0<X) (hx2 : X^2=W) (hbx : b*X≤14) (hR0 : 120≤R)
    (hRx : 6/5*X≤R) (hC : C≤17/50) :
    (∫u in (0:ℝ)..b,u*directMajorant q u 1) ≤ 64/81 := by
  have hw : 0≤W := hx2 ▸ sq_nonneg X
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb
    ((by unfold directMajorant; fun_prop : Continuous (fun u : ℝ => u*directMajorant q u 1)).intervalIntegrable 0 b)
    ((by fun_prop : Continuous (fun u : ℝ => W*(u*Real.exp (-(9/8*X)*u)))).intervalIntegrable 0 b)
    (by intro u hu
        have h := middle_positive_point_twelve q hq hu.1 (hu.2.trans hb1) hW hR hJ hX hx2
          ((mul_le_mul_of_nonneg_right hu.2 hX.le).trans hbx) hR0 hRx hC
        nlinarith only [mul_le_mul_of_nonneg_left h hu.1])
  rw [intervalIntegral.integral_const_mul] at hh
  have hi := integral_linear_exp (h:=0) (a:=b) hb (show 0<9/8*X by positivity)
  simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hi
  apply (hh.trans (mul_le_mul_of_nonneg_left hi hw)).trans
  rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos (by positivity))]
  nlinarith only [hx2]

theorem middle_small_positive_short_tenth {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {b W R : ℝ} (hb : 0≤b) (hb1 : b≤17/100) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤8/25*W)
    (hw : 0<W) (hd : 49/50*Real.sqrt W≤R-2) :
    (∫u in (0:ℝ)..b,u*directMajorant q u 1)≤64/81 := by
  let X := Real.sqrt W
  have hx : 0<X := Real.sqrt_pos.mpr hw
  have hxx : X^2=W := Real.sq_sqrt hw.le
  have he : Real.exp (729/4000:ℝ)≤4000/3271 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (729/4000:ℝ)<1)).trans_eq (by norm_num)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb
    ((by unfold directMajorant; fun_prop : Continuous (fun u : ℝ => u*directMajorant q u 1)).intervalIntegrable 0 b)
    ((by fun_prop : Continuous (fun u : ℝ => (W*(4000/3271))*(u*Real.exp (-(5/4*X)*u)))).intervalIntegrable 0 b)
    (by intro u hu
        have h := middle_signed_curved_majorant q hq hu.1 (hu.2.trans (hb1.trans (by norm_num))) hW hR hJ (k:=1/10)
          (by linarith only [hu.2,hb1])
        have hu' : -(R-2)*u-1/10*W*u^2 ≤ 729/4000+ (-(5/4*X)*u) := by
          change 49/50*X≤R-2 at hd
          nlinarith only [mul_le_mul_of_nonneg_right hd hu.1,
            sq_nonneg (X*u-27/20),congrArg (fun x : ℝ => x*u^2) hxx]
        have e := Real.exp_le_exp.mpr hu'
        rw [Real.exp_add] at e
        have e' := e.trans (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))
        nlinarith only [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left e' hw.le)) hu.1])
  rw [intervalIntegral.integral_const_mul] at hh
  have hi := integral_linear_exp (h:=0) (a:=b) hb (show 0<5/4*X by positivity)
  simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hi
  apply (hh.trans (mul_le_mul_of_nonneg_left hi (by positivity))).trans
  rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos (by positivity))]
  nlinarith only [hxx,hw.le]

theorem middle_small_positive_short {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {b W R : ℝ} (hb : 0≤b) (hb1 : b≤7/50) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤27/100*W)
    (hw : 0<W) (hd : 21/20*Real.sqrt W≤R-2) :
    (∫u in (0:ℝ)..b,u*directMajorant q u 1)≤64/81 :=
  middle_small_positive_short_tenth q hq hb (hb1.trans (by norm_num)) hW hR
    (hJ.trans (mul_le_mul_of_nonneg_right (by norm_num) hw.le)) hw
    ((mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg W)).trans hd)

end Borcea
