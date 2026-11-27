import Borcea.EndpointTenthLogDrop
import Borcea.EndpointTenthFockPhysics
import Borcea.EndpointTenthPickBounds

namespace Borcea
open BorceaVariance Polynomial
open scoped ComplexConjugate

/-- Probing one half-radius above or below the mark controls the absolute
imaginary reciprocal mean, in all degrees for which a tenth-radius mark survives. -/
theorem EndpointViolation.tenth_imaginary_drift_le {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    |(mean (reciprocalFamily a ζ)).im| ≤ (8/5)*a := by
  let q := reciprocalFamily a ζ
  let μ := mean q
  let mass := (m:ℝ)*a^2
  let s : ℝ := if μ.im<0 then -1 else 1
  let u := (a/2*s:ℝ)*Complex.I
  let w := (a:ℂ)-u
  let Q := unmarkedPolynomial z i
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  obtain ⟨_,hmass,_⟩ := v.tenth_fock_parameters hm ha ζ hζ
  change 12≤mass at hmass
  have hs : s^2=1 := by dsimp [s]; split <;> norm_num
  have hsign : s*μ.im=|μ.im| := by
    dsimp only [s]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have hu : ‖u‖=a/2 := by
    simp only [u,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    have hs1 : |s|=1 := by dsimp only [s]; split <;> norm_num
    rw [hs1,mul_one,abs_of_nonneg (by positivity)]
  have hw : ‖w‖≤3*a/2 := by
    have h := norm_sub_le (a:ℂ) u
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le,hu] at h
    change ‖(a:ℂ)-u‖≤3*a/2
    linarith
  have hw2 : ‖w‖^2=5*a^2/4 := by
    rw [Complex.sq_norm]
    simp only [w,u,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,sub_zero,zero_sub,add_zero]
    nlinarith only [congrArg (fun t:ℝ=>a^2*t) hs]
  have hpoly : rootPoly z=(Polynomial.X-C (a:ℂ))*Q := by
    rw [rootPoly,←Finset.mul_prod_erase Finset.univ (fun j=>Polynomial.X-C (z j)) (Finset.mem_univ i),v.mark_eq]
    rfl
  have hder : (rootPoly z).derivative.eval w=1*Q.eval w+(-u)*Q.derivative.eval w := by
    rw [hpoly]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
      eval_add,eval_one,eval_mul,eval_sub,eval_X,eval_C]
    dsimp only [w]; ring
  let P := ‖1+(-u)*((m:ℂ)*conj w)‖
  have hprice : P≤1+3*mass/4 := by
    have h := norm_add_le (1:ℂ) ((-u)*((m:ℂ)*conj w))
    rw [norm_one,norm_mul (-u),norm_neg,hu,norm_mul (m:ℂ),Complex.norm_natCast,Complex.norm_conj] at h
    change ‖1+(-u)*((m:ℂ)*conj w)‖≤1+3*mass/4
    dsimp only [mass]
    nlinarith only [h,mul_le_mul_of_nonneg_left hw (mul_nonneg hp.le hmR.le)]
  have hpk : probePick P 5 ≤ 6+3*mass/4 := by
    obtain ⟨c,⟨hc,hc1⟩,h⟩ := probePick_attained (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤5)
    change probePick P 5 = _ at h
    rw [h]; nlinarith only [mul_le_of_le_one_right (show 0≤P from norm_nonneg _) hc1,hprice,sq_nonneg c]
  have hd := v.unmarked_gaussian_derivative (by omega) (by linarith) w 1 (-u)
    (r:=a/10) (by positivity) (by linarith only [hw,ha])
  change ‖1*Q.eval w+(-u)*Q.derivative.eval w‖ ≤ _ at hd
  rw [←hder,norm_neg,hu,show a/2/(a/10)=5 by field_simp; ring] at hd
  change _ ≤ Real.exp _*probePick P 5 at hd
  have hdrop := v.log_drop_two ζ hζ u (by rw [hu]; linarith)
  change (m:ℝ)+1≤‖(rootPoly z).derivative.eval w‖*Real.exp
    ((u*(∑j,q j)+u^2*(∑j,q j^2)/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))) at hdrop
  have hM : (u*(∑j,q j)).re= -(m:ℝ)*(a/2)*|μ.im| := by
    rw [sum_eq_card_mul_mean hm0,←hsign]
    simp only [μ,u,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im,Complex.I_re,Complex.I_im]
    ring
  have hQ := (v.gaussian_reciprocal_moments hm0 ζ hζ)
  have hsecond : ‖∑j,q j^2‖≤(m:ℝ) := hQ.2.2.2.2.2.1.trans hQ.1
  have hsigned : (u^2*(∑j,q j^2)/2).re ≤ (m:ℝ)*a^2/8 := by
    have hh := Complex.re_le_norm (u^2*(∑j,q j^2)/2)
    rw [norm_div,norm_mul,norm_pow,hu] at hh
    norm_num only [Complex.norm_ofNat] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left hsecond (sq_nonneg a)]
  have hthird : (m:ℝ)*‖u‖^3/(3*(1-‖u‖)) ≤ mass/100 := by
    rw [hu,div_le_iff₀ (by linarith : 0<3*(1-a/2))]
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hmR.le (sq_nonneg a))]
  by_contra! hbig
  change (8/5)*a < |μ.im| at hbig
  have hdrift := mul_le_mul_of_nonneg_left hbig.le (mul_nonneg hmR.le hp.le)
  have hE : 1-a+‖w‖+a/10+(m:ℝ)*(‖w‖^2+(a/10)^2)/2+
      ((u*(∑j,q j)+u^2*(∑j,q j^2)/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))) ≤ 2 := by
    rw [Complex.add_re,hM,hw2]
    dsimp only [mass] at hthird
    nlinarith only [hw,ha,hsigned,hthird,hdrift,mul_nonneg hmR.le (sq_nonneg a)]
  have hraw := hdrop.trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  rw [mul_right_comm,←Real.exp_add] at hraw
  have hex : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2).trans (by norm_num)
  have hpk0 : 0≤probePick P 5 := by
    have hh := probePick_majorizes (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤5)
      (by norm_num : (0:ℝ)≤1)
    norm_num at hh
    linarith
  have hbound := mul_le_mul ((Real.exp_le_exp.mpr hE).trans hex) hpk hpk0 (by norm_num : (0:ℝ)≤9)
  have hcap : 100*mass≤(m:ℝ) := by
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2) hmR.le]
  linarith only [hraw,hbound,hcap,hmass]

end Borcea

