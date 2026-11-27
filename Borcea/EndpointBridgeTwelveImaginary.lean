import Borcea.EndpointBridgeMassFloor
import Borcea.EndpointBridgeFockBoxes300
import Borcea.EndpointTenthImaginaryDrift
import Borcea.EndpointTenthFockPhysics
import Borcea.EndpointTenthPickBounds

namespace Borcea
open BorceaVariance Polynomial
open scoped ComplexConjugate

/-- A full-radius imaginary probe retains the imaginary reciprocal energy in
the moderate-radius annulus up to radius 0.12, using the physical mass lower bound in the terminal comparison. -/
theorem EndpointViolation.bridge_twelve_imaginary {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha0 : 1/10≤a) (ha : a≤3/25) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let I := (∑j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)
    |(mean (reciprocalFamily a ζ)).im|/a ≤ I+14/25-(19/10)/((m:ℝ)*a^2) := by
  let q := reciprocalFamily a ζ
  let μ := mean q
  let mass := (m:ℝ)*a^2
  let I := (∑j,(q j).im^2)/(m:ℝ)
  let b := |μ.im|/a
  let s : ℝ := if μ.im<0 then -1 else 1
  let u := (a*s:ℝ)*Complex.I
  let w := (a:ℂ)-u
  let Q := unmarkedPolynomial z i
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hf := (v.compact_inner_mass_floor hm ha0 (by linarith only [ha]) ζ hζ).1
  change 1-a^2≤secondMoment q at hf
  have hW : 616/625*(m:ℝ)≤∑j,‖q j‖^2 := by
    rw [sum_sq_eq_card_mul_secondMoment hm0 q]
    have hs' : 616/625≤secondMoment q := by linarith only [hf,pow_le_pow_left₀ hp.le ha 2]
    linarith only [mul_le_mul_of_nonneg_left hs' hmR.le]
  have hs : s^2=1 := by dsimp [s]; split <;> norm_num
  have hsign : s*μ.im=|μ.im| := by
    dsimp only [s]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have hu : ‖u‖=a := by
    simp only [u,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    have hs1 : |s|=1 := by dsimp only [s]; split <;> norm_num
    rw [hs1,mul_one,abs_of_pos hp]
  have hw : ‖w‖≤2*a := by
    have h := norm_sub_le (a:ℂ) u
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le,hu] at h
    change ‖(a:ℂ)-u‖≤2*a
    linarith
  have hw2 : ‖w‖^2=2*a^2 := by
    rw [Complex.sq_norm]
    simp only [w,u,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,sub_zero,zero_sub,add_zero]
    nlinarith only [congrArg (fun t:ℝ=>a^2*t) hs]
  have hw' : ‖w‖≤3/2*a := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    nlinarith only [hw2,sq_nonneg a]
  have hpoly : rootPoly z=(Polynomial.X-C (a:ℂ))*Q := by
    rw [rootPoly,←Finset.mul_prod_erase Finset.univ (fun j=>Polynomial.X-C (z j)) (Finset.mem_univ i),v.mark_eq]
    rfl
  have hder : (rootPoly z).derivative.eval w=1*Q.eval w+(-u)*Q.derivative.eval w := by
    rw [hpoly]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
      eval_add,eval_one,eval_mul,eval_sub,eval_X,eval_C]
    dsimp only [w]; ring
  let P := ‖1+(-u)*((m:ℂ)*conj w)‖
  have hprice : P≤1+2*mass := by
    have h := norm_add_le (1:ℂ) ((-u)*((m:ℂ)*conj w))
    rw [norm_one,norm_mul (-u),norm_neg,hu,norm_mul (m:ℂ),Complex.norm_natCast,Complex.norm_conj] at h
    change ‖1+(-u)*((m:ℂ)*conj w)‖≤1+2*mass
    dsimp only [mass]
    nlinarith only [h,mul_le_mul_of_nonneg_left hw (mul_nonneg hp.le hmR.le)]
  have hpk : probePick P 10 ≤ 11+2*mass := by
    obtain ⟨c,⟨hc,hc1⟩,h⟩ := probePick_attained (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤10)
    change probePick P 10 = _ at h
    rw [h]; nlinarith only [mul_le_of_le_one_right (show 0≤P from norm_nonneg _) hc1,hprice,sq_nonneg c]
  have hd := v.unmarked_gaussian_derivative (by omega) (by linarith) w 1 (-u)
    (r:=a/10) (by positivity) (by linarith only [hw',ha])
  change ‖1*Q.eval w+(-u)*Q.derivative.eval w‖ ≤ _ at hd
  rw [←hder,norm_neg,hu,show a/(a/10)=10 by field_simp] at hd
  change _ ≤ Real.exp _*probePick P 10 at hd
  have hdrop := v.log_drop_two ζ hζ u (by rw [hu]; linarith)
  change (m:ℝ)+1≤‖(rootPoly z).derivative.eval w‖*Real.exp
    ((u*(∑j,q j)+u^2*(∑j,q j^2)/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))) at hdrop
  have hM : (u*(∑j,q j)).re= -(m:ℝ)*a*|μ.im| := by
    rw [sum_eq_card_mul_mean hm0,←hsign]
    simp only [μ,u,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im,Complex.I_re,Complex.I_im]
    ring
  have hQ := (v.gaussian_reciprocal_moments hm0 ζ hζ)
  have hQr := hQ.2.2.2.2.1
  change (∑j,q j^2).re=(∑j,‖q j‖^2)-2*(∑j,(q j).im^2) at hQr
  change 616/625*(m:ℝ)≤∑j,‖q j‖^2 at hW
  have hJ : (∑j,(q j).im^2)=(m:ℝ)*I := by dsimp only [I]; field_simp
  have hu2 : u^2= -((a^2:ℝ):ℂ) := by
    simp only [u,mul_pow,Complex.I_sq,←Complex.ofReal_pow,mul_neg,mul_one]
    push_cast
    have hsc := congrArg ((↑):ℝ→ℂ) hs
    push_cast at hsc
    rw [hsc,mul_one]
  have hsigned : (u^2*(∑j,q j^2)/2).re ≤ mass*(I-308/625) := by
    rw [hu2]
    simp only [neg_mul,neg_div,Complex.neg_re,Complex.div_ofNat_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [hQr,hJ]
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left hW (sq_nonneg a)]
  have hthird : (m:ℝ)*‖u‖^3/(3*(1-‖u‖)) ≤ (23/500)*mass := by
    rw [hu,div_le_iff₀ (by linarith : 0<3*(1-a))]
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hmR.le (sq_nonneg a))]
  change b≤I+14/25-(19/10)/((m:ℝ)*a^2)
  by_contra! hbig
  have hmass0 : 0<mass := by dsimp only [mass]; positivity
  have hdrift := mul_le_mul_of_nonneg_left hbig.le hmass0.le
  change mass*(I+14/25-(19/10)/mass)≤mass*b at hdrift
  rw [mul_sub,show mass*((19/10)/mass)=19/10 by field_simp] at hdrift
  have hb : |μ.im|=b*a := by dsimp only [b]; field_simp
  have hE : 1-a+‖w‖+a/10+(m:ℝ)*(‖w‖^2+(a/10)^2)/2+
      ((u*(∑j,q j)+u^2*(∑j,q j^2)/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))) ≤ 3 := by
    rw [Complex.add_re,hM,hw2,hb]
    dsimp only [mass] at hthird hsigned hdrift
    nlinarith only [hw',ha,hsigned,hthird,hdrift,mul_nonneg hmR.le (sq_nonneg a)]
  have hraw := hdrop.trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  rw [mul_right_comm,←Real.exp_add] at hraw
  have hex : Real.exp (3:ℝ)≤21 := by
    rw [show (3:ℝ)=((3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1≤11/4 by linarith [Real.exp_one_lt_d9]) 3).trans (by norm_num)
  have hpk0 : 0≤probePick P 10 := by
    have hh := probePick_majorizes (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤10)
      (by norm_num : (0:ℝ)≤1)
    norm_num at hh
    linarith
  have hbound := mul_le_mul ((Real.exp_le_exp.mpr hE).trans hex) hpk hpk0 (by norm_num : (0:ℝ)≤21)
  have hcap : 69*mass≤(m:ℝ) := by
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2) hmR.le]
  have hm14 : 14≤mass := by
    have H := (CompactFock.compact_mass_thresholds hm v ζ hζ ha0 (by linarith only [ha])).2.1 (by linarith only [ha])
    change 1440/100<mass at H
    linarith only [H]
  linarith only [hraw,hbound,hcap,hm14]

end Borcea





