import Borcea.EndpointInnerImaginaryCurvature
import Borcea.EndpointTenthImaginaryDrift
import Borcea.EndpointTenthFockPhysics
import Borcea.EndpointTenthPickBounds

namespace Borcea
open BorceaVariance Polynomial
open scoped ComplexConjugate

/-- The probe halfway to the origin, with an imaginary component of the same
length, remains in the median Gaussian disk throughout the inner window gap. -/
theorem EndpointViolation.diagonal_imaginary_drift {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hal : 3/20≤a) (hau : a≤29/100) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/100) :
    |(mean (reciprocalFamily a ζ)).im|≤101/100*a := by
  let q := reciprocalFamily a ζ
  let μ := mean q
  let mass := (m:ℝ)*a^2
  let C := ∑j,q j^2
  let s : ℝ := if μ.im<0 then -1 else 1
  let u : ℂ := ⟨a/2,a*s/2⟩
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
  have hu2 : ‖u‖^2=a^2/2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (a/2)*(a/2)+(a*s/2)*(a*s/2)=a^2/2
    nlinarith only [congrArg (fun x : ℝ=>a^2*x) hs]
  have hw2 : ‖w‖^2=a^2/2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (a-a/2)*(a-a/2)+(0-a*s/2)*(0-a*s/2)=a^2/2
    nlinarith only [congrArg (fun x : ℝ=>a^2*x) hs]
  have up : 0<‖u‖ := by nlinarith only [hu2,norm_nonneg u,sq_pos_of_pos ap]
  have ub : ‖u‖≤71/100*a := by
    apply (pow_le_pow_iff_left₀ up.le (by positivity) (by decide : (2:ℕ)≠0)).mp
    nlinarith only [hu2,sq_nonneg a]
  have hsame : ‖w‖=‖u‖ := by nlinarith only [hu2,hw2,norm_nonneg w,up]
  have hpoly : rootPoly z=(Polynomial.X-Polynomial.C (a:ℂ))*Q := by
    rw [rootPoly,←Finset.mul_prod_erase Finset.univ (fun j=>Polynomial.X-Polynomial.C (z j)) (Finset.mem_univ i),v.mark_eq]
    rfl
  have hder : (rootPoly z).derivative.eval w=1*Q.eval w+(-u)*Q.derivative.eval w := by
    rw [hpoly]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
      eval_add,eval_one,eval_mul,eval_sub,eval_X,eval_C]
    dsimp only [w];ring
  let P := ‖1+(-u)*((m:ℂ)*conj w)‖
  have PP : P≤1+mass/2 := by
    have H := norm_add_le (1:ℂ) ((-u)*((m:ℂ)*conj w))
    rw [norm_one,norm_mul (-u),norm_neg,norm_mul (m:ℂ),Complex.norm_natCast,Complex.norm_conj,hsame] at H
    dsimp only [P,mass];nlinarith only [H,congrArg (fun x : ℝ=>(m:ℝ)*x) hu2]
  have pick : probePick P 8≤9+mass/2 := by
    obtain ⟨c,⟨hc,hc1⟩,h⟩ := probePick_attained (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤8)
    rw [h];nlinarith only [PP,sq_nonneg c,mul_le_of_le_one_right (show 0≤P from norm_nonneg _) hc1]
  have H := v.unmarked_gaussian_derivative (by omega) (by linarith only [hau]) w 1 (-u)
    (r:=‖u‖/8) (by positivity) (by linarith only [hsame,ub,hau])
  change ‖1*Q.eval w+(-u)*Q.derivative.eval w‖≤_ at H
  rw [←hder,norm_neg,show ‖u‖/(‖u‖/8)=8 by field_simp] at H
  change _≤Real.exp _*probePick P 8 at H
  have drop := v.log_drop_two ζ hζ u (by linarith only [ub,hau])
  change (m:ℝ)+1≤‖(rootPoly z).derivative.eval w‖*Real.exp
    ((u*(∑j,q j)+u^2*C/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))) at drop
  have linear : (u*(∑j,q j)).re=(m:ℝ)*a/2*(μ.re-|μ.im|) := by
    rw [sum_eq_card_mul_mean hm0,←hsign]
    simp only [μ,u,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im]
    ring
  have hci := v.hundredth_imaginary_curvature hm0 ζ hζ hal hd
  change |C.im|≤73/100*(m:ℝ) at hci
  have sqc : u^2=⟨0,a^2*s/2⟩ := by
    apply Complex.ext <;> simp only [pow_two,u,Complex.mul_re,Complex.mul_im]
    · nlinarith only [congrArg (fun x : ℝ=>a^2*x) hs]
    · ring
  have signed : (u^2*C/2).re≤73/400*mass := by
    rw [sqc,Complex.div_ofNat_re,Complex.mul_re]
    change (0*C.re-(a^2*s/2)*C.im)/2≤73/400*mass
    dsimp only [mass]
    have sc : -s*C.im≤|C.im| := by dsimp only [s]; split_ifs <;> first | simpa using le_abs_self C.im | simpa using neg_le_abs C.im
    nlinarith only [mul_le_mul_of_nonneg_right (sc.trans hci) (sq_nonneg a)]
  have remainder {U L g : ℝ} (au : a≤U) (la : L≤a) (lp : 0<L)
      (g0 : 0≤g) (gg : (71/200)*U≤g*(3*(1-(71/100)*U))) (gg' : 1/(200*L)+g≤13/200) :
      (m:ℝ)*a/2*μ.re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))≤13/200*mass := by
    have cube : (m:ℝ)*‖u‖^3/(3*(1-‖u‖))≤g*mass := by
      rw [div_le_iff₀ (by linarith only [ub,hau] : 0<3*(1-‖u‖))]
      have cg : ‖u‖/2≤g*(3*(1-‖u‖)) := by
        nlinarith only [gg,ub,au,mul_le_mul_of_nonneg_left (show ‖u‖≤71/100*U by linarith only [ub,au]) g0]
      dsimp only [mass]
      nlinarith only [mul_le_mul_of_nonneg_right cg (mul_nonneg hmR.le (sq_nonneg a)),
        congrArg (fun x : ℝ=>(m:ℝ)*‖u‖*x) hu2]
    have dg : μ.re≤a/(100*L) := by
      change μ.re≤1/100 at hd
      apply hd.trans;rw [le_div_iff₀ (by positivity)];linarith only [la]
    have dr : (m:ℝ)*a/2*μ.re≤(1/(200*L))*mass := by
      apply (mul_le_mul_of_nonneg_left dg (by positivity : 0≤(m:ℝ)*a/2)).trans_eq
      dsimp only [mass];ring
    linarith only [dr,cube,mul_le_mul_of_nonneg_right gg' hmass.le]
  have rr : (m:ℝ)*a/2*μ.re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖))≤13/200*mass := by
    by_cases low : a≤1/5
    · exact remainder low hal (by norm_num) (g:=28/1000) (by norm_num) (by norm_num) (by norm_num)
    by_cases mid : a≤6/25
    · exact remainder mid (le_of_not_ge low) (by norm_num) (g:=35/1000) (by norm_num) (by norm_num) (by norm_num)
    exact remainder hau (le_of_not_ge mid) (by norm_num) (g:=44/1000) (by norm_num) (by norm_num) (by norm_num)
  by_contra! big
  change 101/100*a < |μ.im| at big
  have expcap : 1-a+‖w‖+‖u‖/8+(m:ℝ)*(‖w‖^2+(‖u‖/8)^2)/2+
      ((u*(∑j,q j)+u^2*C/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖)))≤2 := by
    rw [Complex.add_re,linear,hw2,div_pow,hu2]
    dsimp only [mass] at rr signed
    nlinarith only [rr,signed,ub,hsame,hau,ap.le,mul_le_mul_of_nonneg_left big.le (mul_nonneg hmR.le ap.le),
      mul_nonneg hmR.le (sq_nonneg a)]
  have raw := drop.trans (mul_le_mul_of_nonneg_right H (Real.exp_pos _).le)
  rw [mul_right_comm,←Real.exp_add] at raw
  have e : Real.exp (2:ℝ)≤8 := by
    rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1≤11/4 by linarith [Real.exp_one_lt_d9]) 2).trans (by norm_num)
  have p0 : 0≤probePick P 8 := by
    have g := probePick_majorizes (show 0≤P from norm_nonneg _) (by norm_num : (0:ℝ)≤8) (by norm_num : (0:ℝ)≤1)
    norm_num at g;linarith
  have bound := mul_le_mul ((Real.exp_le_exp.mpr expcap).trans e) pick p0 (by norm_num : (0:ℝ)≤8)
  have cap : mass≤9/100*(m:ℝ) := by
    dsimp only [mass];nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le hau 2) hmR.le,hmR.le]
  have deg : (299:ℝ)≤m := by exact_mod_cast hm
  linarith only [raw,bound,cap,deg]

end Borcea

