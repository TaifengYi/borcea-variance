import Borcea.EndpointInnerImaginaryCurvature
import Borcea.EndpointTenthImaginaryDrift
import Borcea.EndpointTenthFockPhysics
import Borcea.EndpointTenthPickBounds

namespace Borcea
open BorceaVariance Polynomial
open scoped ComplexConjugate

/-- An off-center median-disk probe bounds the imaginary reciprocal mean
through radius seven twenty-fifths, retaining the mixed quadratic moment and degree correction. -/
theorem EndpointViolation.twenty_eight_fock_imaginary_rebate {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hau : a≤7/25) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤a/6)
    (hcurv : (19/100)*(m:ℝ)≤(∑j,(reciprocalFamily a ζ j)^2).re) :
    |(mean (reciprocalFamily a ζ)).im|≤393/500*a+(37/100)*a*|(∑j,(reciprocalFamily a ζ j)^2).im|/(m:ℝ)-(5/2)/((m:ℝ)*a) := by
  let q := reciprocalFamily a ζ
  let μ := mean q
  let mass := (m:ℝ)*a^2
  let C := ∑j,q j^2
  let s : ℝ := if μ.im<0 then -1 else 1
  let u : ℂ := ⟨37*a/100,27*a*s/50⟩
  let w := (a:ℂ)-u
  let Q := unmarkedPolynomial z i
  have ap := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmass : 0<mass := by dsimp [mass]; positivity
  have hs : s^2=1 := by dsimp [s]; split <;> norm_num
  have hsign : s*μ.im=|μ.im| := by
    dsimp only [s];split_ifs with h
    · rw [abs_of_neg h];ring
    · rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have hu2 : ‖u‖^2=(857/2000)*a^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (37*a/100)*(37*a/100)+(27*a*s/50)*(27*a*s/50)=_
    nlinarith only [congrArg (fun x : ℝ=>a^2*x) hs]
  have hw2 : ‖w‖^2=(1377/2000)*a^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (a-37*a/100)*(a-37*a/100)+(0-27*a*s/50)*(0-27*a*s/50)=_
    nlinarith only [congrArg (fun x : ℝ=>a^2*x) hs]
  have up : 0<‖u‖ := by nlinarith only [hu2,norm_nonneg u,sq_pos_of_pos ap]
  have ub : ‖u‖≤6547/10000*a := by
    apply (pow_le_pow_iff_left₀ up.le (by positivity) (by decide : (2:ℕ)≠0)).mp
    nlinarith only [hu2,sq_nonneg a]
  have wb : ‖w‖≤4149/5000*a := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    nlinarith only [hw2,sq_nonneg a]
  have hpoly : rootPoly z=(Polynomial.X-Polynomial.C (a:ℂ))*Q := by
    rw [rootPoly,←Finset.mul_prod_erase Finset.univ (fun j=>Polynomial.X-Polynomial.C (z j)) (Finset.mem_univ i),v.mark_eq]
    rfl
  have hder : (rootPoly z).derivative.eval w=1*Q.eval w+(-u)*Q.derivative.eval w := by
    rw [hpoly]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
      eval_add,eval_one,eval_mul,eval_sub,eval_X,eval_C]
    dsimp only [w];ring
  let P := ‖1+(-u)*((m:ℂ)*conj w)‖
  have PP : P≤1+(11/20)*mass := by
    have H := norm_add_le (1:ℂ) ((-u)*((m:ℂ)*conj w))
    rw [norm_one,norm_mul (-u),norm_neg,norm_mul (m:ℂ),Complex.norm_natCast,Complex.norm_conj] at H
    dsimp only [P,mass];nlinarith only [H,mul_le_mul_of_nonneg_left (mul_le_mul ub wb (norm_nonneg _) (by positivity)) hmR.le,mul_nonneg hmR.le (sq_nonneg a)]
  have pick : probePick P 24≤25+(11/20)*mass := by
    obtain ⟨c,⟨hc,hc1⟩,h⟩ := probePick_attained (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤24)
    rw [h];nlinarith only [PP,sq_nonneg c,mul_le_of_le_one_right (show 0≤P from norm_nonneg _) hc1]
  have H := v.unmarked_gaussian_derivative (by omega) (by linarith only [hau]) w 1 (-u)
    (r:=‖u‖/24) (by positivity) (by linarith only [wb,ub,hau])
  change ‖1*Q.eval w+(-u)*Q.derivative.eval w‖≤_ at H
  rw [←hder,norm_neg,show ‖u‖/(‖u‖/24)=24 by field_simp] at H
  change _≤Real.exp _*probePick P 24 at H
  have drop := v.log_drop_two ζ hζ u (by linarith only [ub,hau])
  change (m:ℝ)+1≤‖(rootPoly z).derivative.eval w‖*Real.exp
    ((u*(∑j,q j)+u^2*C/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))) at drop
  have linear : (u*(∑j,q j)).re=(m:ℝ)*(37/100)*a*μ.re-(m:ℝ)*(27/50)*a*|μ.im| := by
    rw [sum_eq_card_mul_mean hm0,←hsign]
    simp only [μ,u,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im]
    ring
  obtain ⟨hW,_,_,_,_,hC,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  have hci : |C.im|≤(m:ℝ) := (Complex.abs_im_le_norm _).trans (hC.trans hW)
  have sqc : u^2=⟨-(1547/10000)*a^2,(999/2500)*a^2*s⟩ := by
    apply Complex.ext <;> simp only [pow_two,u,Complex.mul_re,Complex.mul_im]
    · nlinarith only [congrArg (fun x : ℝ=>a^2*x) hs]
    · ring
  have signed : (u^2*C/2).re≤-(29393/2000000)*mass+(999/5000)*a^2*|C.im| := by
    rw [sqc,Complex.div_ofNat_re,Complex.mul_re]
    change (-(1547/10000)*a^2*C.re-(999/2500)*a^2*s*C.im)/2≤-(29393/2000000)*mass+(999/5000)*a^2*|C.im|
    change (19/100)*(m:ℝ)≤C.re at hcurv
    dsimp only [mass]
    have sc : -s*C.im≤|C.im| := by dsimp only [s]; split_ifs <;> first | simpa using le_abs_self C.im | simpa using neg_le_abs C.im
    nlinarith only [mul_le_mul_of_nonneg_right sc (sq_nonneg a),
      mul_le_mul_of_nonneg_left hcurv (sq_nonneg a),mul_nonneg hmR.le (sq_nonneg a)]
  have rr : (m:ℝ)*(37/100)*a*μ.re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))≤938/10000*mass := by
    have cube : (m:ℝ)*‖u‖^3/(3*(1-‖u‖))≤(321/10000)*mass := by
      rw [div_le_iff₀ (by linarith only [ub,hau] : 0<3*(1-‖u‖))]
      have cg : (857/2000)*‖u‖≤(321/10000)*(3*(1-‖u‖)) := by linarith only [ub,hau]
      dsimp only [mass]
      nlinarith only [mul_le_mul_of_nonneg_right cg (mul_nonneg hmR.le (sq_nonneg a)),
        congrArg (fun x : ℝ=>(m:ℝ)*‖u‖*x) hu2]
    have dr : (m:ℝ)*(37/100)*a*μ.re≤(37/600)*mass := by
      change μ.re≤a/6 at hd
      dsimp only [mass]; nlinarith only [mul_le_mul_of_nonneg_left hd (show 0≤(m:ℝ)*a by positivity)]
    nlinarith only [dr,cube,hmass.le]
  by_contra! big
  change 393/500*a+(37/100)*a*|(∑j,(reciprocalFamily a ζ j)^2).im|/(m:ℝ)-(5/2)/((m:ℝ)*a) < |μ.im| at big
  have rebate : (393/500)*(m:ℝ)*a^2+(37/100)*a^2*|C.im|-5/2≤(m:ℝ)*a*|μ.im| := by
    have h := mul_le_mul_of_nonneg_left big.le (mul_nonneg hmR.le ap.le)
    rw [mul_sub,mul_add,show (m:ℝ)*a*((5/2)/((m:ℝ)*a))=5/2 by field_simp] at h
    have cross : (m:ℝ)*a*((37/100)*a*|C.im|/(m:ℝ))=(37/100)*a^2*|C.im| := by field_simp
    change (m:ℝ)*a*(393/500*a)+(m:ℝ)*a*((37/100)*a*|C.im|/(m:ℝ))-5/2≤_ at h
    rw [cross] at h
    nlinarith only [h]
  have expcap : 1-a+‖w‖+‖u‖/24+(m:ℝ)*(‖w‖^2+(‖u‖/24)^2)/2+
      ((u*(∑j,q j)+u^2*C/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖)))≤47/20 := by
    rw [Complex.add_re,linear,hw2,div_pow,hu2]
    dsimp only [mass] at rr signed
    nlinarith only [rr,signed,ub,wb,hau,ap.le,rebate,
      mul_nonneg hmR.le (sq_nonneg a)]
  have raw := drop.trans (mul_le_mul_of_nonneg_right H (Real.exp_pos _).le)
  rw [mul_right_comm,←Real.exp_add] at raw
  have e : Real.exp (47/20:ℝ)≤11 := by
    apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ)≠0) (by norm_num)
    rw [←Real.exp_nat_mul,show ((20:ℕ):ℝ)*(47/20)=(47:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1≤27183/10000 by linarith [Real.exp_one_lt_d9]) 47).trans (by norm_num)
  have p0 : 0≤probePick P 24 := by
    have g := probePick_majorizes (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤24) (by norm_num : (0:ℝ)≤1)
    norm_num at g;linarith
  have cap : mass≤49/625*(m:ℝ) := by
    dsimp only [mass]; nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le hau 2) hmR.le,hmR.le]
  have deg : (299:ℝ)≤m := by exact_mod_cast hm
  have coef : ((m:ℝ)+1)≤11*probePick P 24 := raw.trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr expcap).trans e) p0)
  by_cases bigdeg : 600≤(m:ℝ)
  · linarith only [coef,pick,cap,bigdeg]
  have refined : probePick P 24≤24+P^2/96 := by
    obtain ⟨c,_,h⟩ := probePick_attained (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤24)
    rw [h]; nlinarith only [sq_nonneg (P-48*c)]
  by_cases meddeg : 350≤(m:ℝ)
  · have p27 : P≤27 := by linarith only [PP,cap,le_of_not_ge bigdeg]
    linarith only [coef,refined,pow_le_pow_left₀ (show 0≤P from norm_nonneg _) p27 2,meddeg]
  have p17 : P≤161/10 := by linarith only [PP,cap,le_of_not_ge meddeg]
  linarith only [coef,refined,pow_le_pow_left₀ (show 0≤P from norm_nonneg _) p17 2,deg]

end Borcea
