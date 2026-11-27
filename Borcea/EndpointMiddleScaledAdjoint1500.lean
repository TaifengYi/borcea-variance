import Borcea.EndpointMiddleScaledAlternative
import Borcea.EndpointMiddleScaled1500Prices
import Borcea.EndpointSharpDerivativeGain
import Borcea.EndpointPositiveGaussianPhysical
import Borcea.EndpointModerateFifteenSector
import Borcea.EndpointMiddleAdjointCells

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

theorem adjoint_bound_interior {m : ℕ} (hm : 1500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ))
    (b : Box) {l A k : ℝ} (hl : 0≤l) (hal : l≤a) (hA : a≤A)
    (hAsec : (b.imag:ℝ)≤23/100 ∨ ((b.imag:ℝ)≤2/5 ∧ 5*(1+A)≤l*(b.root:ℝ)))
    (c0 : (b.imag:ℝ)<1/2) (lo : 0<(b.lo:ℝ)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let M := ∑j,q j
    let X := Real.sqrt W
    ∀ (_ : (b.root:ℝ)≤X) (_ : 0<W) (_ : (b.lo:ℝ)*X≤M.re) (_ : (∑j,(q j).im^2)≤(b.imag:ℝ)*W)
      (_ : (∫u in (0:ℝ)..a,u^2*directMajorant q u 1)≤k)
      (_ : (angularWeight b:ℝ)*(1/38+k)+121/200*min 1 ((68/25)*A/(1+A))<85/100), False := by
  intro q W M X root wp hL jI integral test
  let Q := ∑j,q j^2
  let B := (angularWeight b:ℝ)
  let K := markedGaussianAdjoint M Q
  let V := X+‖M‖
  let F (u : ℝ) := originProduct q 1 u
  let G (u : ℝ) := (u:ℂ)^2*adjointCubic q u*K u
  let D (u : ℝ) := u^2*directMajorant q u 1
  have hm0 : 0<m := by omega
  have mr : (1500:ℝ)≤m := by exact_mod_cast hm
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hp := v.radius_pos
  have xp : 0<X := Real.sqrt_pos.mpr wp
  have xx : X^2=W := Real.sq_sqrt wp.le
  have hV : 0<V := add_pos_of_pos_of_nonneg xp (norm_nonneg _)
  have cc : 0<1-2*(b.imag:ℝ) := by linarith only [c0]
  have bval : B=1+1/(1-2*(b.imag:ℝ))+min (1/(b.lo:ℝ)) (9/10+(11/25)/(1-2*(b.imag:ℝ))) := by dsimp only [B,angularWeight];push_cast;rfl
  have b0 : 0≤B := by rw [bval];positivity
  obtain ⟨wm,_,hR,ji,curv,nQ,size⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at wm
  change 0≤M.re at hR
  change Q.re=W-2*∑j,(q j).im^2 at curv
  change ‖Q‖≤W at nQ
  change a*‖M‖^2≤2*(m:ℝ)*M.re at size
  have cq : (1-2*(b.imag:ℝ))*W≤Q.re := by linarith only [curv,jI]
  have qp := (mul_pos cc wp).trans_le cq
  have rp := (mul_pos lo xp).trans_le hL
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have sector : 85/100≤V*‖K 0‖ := by
    rcases hAsec with e|e
    · apply markedGaussianAdjoint_sector M Q wp hR _ nQ
      linarith only [jI,curv,mul_le_mul_of_nonneg_right e wp.le]
    · apply markedGaussianAdjoint_scaled_angle M Q wp hR curv nQ
      · exact jI.trans (mul_le_mul_of_nonneg_right e.1 wp.le)
      · let J := ∑j,(q j).im^2
        change a*J≤2*(1+a)*M.re at ji
        have hAX : 5*(1+a)≤a*X := (by linarith only [hA] : 5*(1+a)≤5*(1+A)).trans
          (e.2.trans ((mul_le_mul_of_nonneg_left root hl).trans (mul_le_mul_of_nonneg_right hal xp.le)))
        apply (mul_le_mul_iff_left₀ hp).mp
        change (5/2*J)*a≤(M.re*X)*a
        nlinarith only [ji,mul_le_mul_of_nonneg_right hAX hR]
  have adj (t : ℝ) (ht : 0≤t) : V*‖K t‖≤B := by
    have ht' : 0<M.re+0*Q.re := by simpa using rp
    have w := (markedGaussianAdjoint_cell_weight M Q (W:=W) hR qp (l:=0) (by norm_num) ht ht').trans (min_le_right _ _)
    simp only [zero_mul,add_zero] at w
    have f : X*(1/M.re)≤1/(b.lo:ℝ) := by
      rw [mul_one_div,div_le_div_iff₀ rp lo];linarith only [hL]
    have nq : ‖Q‖/Q.re≤1/(1-2*(b.imag:ℝ)) := by
      rw [div_le_div_iff₀ qp cc];nlinarith only [mul_le_mul_of_nonneg_right nQ cc.le,cq]
    let c := 1-2*(b.imag:ℝ)
    have mm : X*(Real.sqrt (Real.pi/(Q.re/2))/2)≤9/10+(11/25)/c := by
      apply (sq_le_sq₀ (by positivity) (by dsimp only [c];positivity)).mp
      rw [mul_pow,div_pow,xx,Real.sq_sqrt (by positivity)]
      calc
        _ = W*Real.pi/(2*Q.re) := by field_simp <;> ring
        _ ≤ Real.pi/(2*c) := by
          rw [div_le_div_iff₀ (by positivity) (by dsimp only [c];positivity)]
          change c*W≤Q.re at cq
          nlinarith only [mul_le_mul_of_nonneg_right cq Real.pi_pos.le]
        _ ≤ (9/10+(11/25)/c)^2 := by
          have pos : 0<c := cc
          rw [show (9/10:ℝ)+(11/25)/c=((9/10)*c+11/25)/c by field_simp <;> ring,div_pow,
            div_le_div_iff₀ (by positivity) (sq_pos_of_pos pos)]
          nlinarith only [mul_nonneg pos.le (sq_nonneg ((9/10)*c-11/25)),
            mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (sq_nonneg c)]
    apply w.trans
    rw [bval]
    change X*min _ (1/M.re)+1+‖Q‖/Q.re≤_
    have mn := le_min ((mul_le_mul_of_nonneg_left (min_le_right (Real.sqrt (Real.pi/(Q.re/2))/2) (1/M.re)) xp.le).trans f)
      ((mul_le_mul_of_nonneg_left (min_le_left (Real.sqrt (Real.pi/(Q.re/2))/2) (1/M.re)) xp.le).trans mm)
    dsimp only [c] at mn
    linarith only [mn,nq]
  have hK : Continuous K := continuous_iff_continuousAt.mpr fun t => (markedGaussianAdjoint_deriv M Q t).continuousAt
  have hF (u : ℝ) : F u=∏ j,(1-(u:ℂ)*q j) := by simp [F,originProduct,QuadraticTangZhang.originProduct]
  have en : ‖F a‖≤1/38 := by
    have eb := v.sharp_derivative_product_cap (by omega) ζ hζ
    have ss : secondMoment q≤1 := by
      have ww := sum_sq_eq_card_mul_secondMoment hm0 q
      change W=(m:ℝ)*secondMoment q at ww
      apply (mul_le_mul_iff_left₀ mp).mp
      nlinarith only [wm,ww]
    have sr : Real.sqrt (secondMoment q)≤1 := (Real.sqrt_le_left zero_le_one).mpr (by simpa only [one_pow] using ss)
    have rt : 38≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [mr])
    change ‖originProduct q a 1‖*Real.sqrt ((m:ℝ)+1)≤(Real.sqrt (secondMoment q))^m at eb
    have eq : F a=originProduct q a 1 := by simp [F,originProduct,QuadraticTangZhang.originProduct]
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_left rt (norm_nonneg (originProduct q a 1)),eb,
      pow_le_one₀ (Real.sqrt_nonneg (secondMoment q)) sr (n:=m)]
  have boundary : V*‖F a*K a‖≤B*(1/38) := by
    rw [norm_mul]
    nlinarith only [mul_le_mul en (adj a hp.le) (mul_nonneg hV.le (norm_nonneg _)) (by norm_num)]
  have prim : V*‖∫u in (0:ℝ)..a,F u‖≤121/200*min 1 ((68/25)*A/(1+A)) := by
    have phys := v.middle_full_primitive_radius hm0 ζ hζ
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a) at phys
    simp_rw [←hF] at phys
    have xxm : X≤(m:ℝ)/38 := (sq_le_sq₀ xp.le (by positivity)).mp
      (by nlinarith only [xx,wm,mul_le_mul_of_nonneg_right mr mp.le])
    have ss : 6*M.re≤a*W := by
      have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
      have rr : (m:ℝ)*(mean q).re=M.re := by rw [Complex.re_sum];change (m:ℝ)*(_/(m:ℝ))=_;field_simp
      rw [ww,←rr]
      nlinarith only [mul_le_mul_of_nonneg_left hd mp.le]
    have nm : ‖M‖≤578/1000*(m:ℝ) := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [size,mul_le_mul_of_nonneg_left ss mp.le,mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left wm hp.le) mp.le,mul_nonneg hp.le (sq_nonneg (m:ℝ))])
    have ev : a*Real.exp (1-a)≤(68/25)*A/(1+A) := by
      have ea := Real.add_one_le_exp a
      have lp : 0<1+a := by linarith only [hp]
      have up : 0<1+A := by linarith only [hp,hA]
      rw [Real.exp_sub,←mul_div_assoc]
      calc
        _ ≤ a*(68/25)/(1+a) := by
          rw [div_le_div_iff₀ (Real.exp_pos _) lp]
          have eb : Real.exp 1≤68/25 := by linarith only [Real.exp_one_lt_d9]
          nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul eb (by linarith only [ea] : 1+a≤Real.exp a)
            lp.le (by norm_num)) hp.le]
        _ ≤ _ := by rw [div_le_div_iff₀ lp up];nlinarith only [hA]
    have vv : V≤121/200*((m:ℝ)+1) := by dsimp only [V];linarith only [xxm,nm]
    have ae : a*Real.exp (1-a)≤1 := by
      rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (a-1)]
    have vmul := mul_le_mul_of_nonneg_right vv (norm_nonneg (∫u in (0:ℝ)..a,F u))
    have fm := le_min ae ev
    linarith only [vmul,phys,fm]
  have hG : Continuous G := by dsimp [G,adjointCubic]; fun_prop
  have hD : Continuous D := by dsimp [D,directMajorant]; fun_prop
  have cubic : V*‖∫u in (0:ℝ)..a,G u‖≤B*k := by
    have base := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=G) hp.le
    apply (mul_le_mul_of_nonneg_left base hV.le).trans
    rw [←intervalIntegral.integral_const_mul]
    apply (intervalIntegral.integral_mono_on (μ:=volume) (f:=fun u=>V*‖G u‖) (g:=fun u=>B*D u) hp.le ((continuous_const.mul hG.norm).intervalIntegrable _ _)
      ((continuous_const.mul hD).intervalIntegrable _ _) ?_).trans
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left integral b0
    · intro u hu
      have ab := adjointCubic_scaled_bound q hq (a:=1) (by norm_num) u
      simp only [Complex.ofReal_one,one_mul,one_pow] at ab
      have swap : directMajorant q 1 u=directMajorant q u 1 := by simp [directMajorant]
      rw [swap] at ab
      have pos : 0≤directMajorant q u 1 := by unfold directMajorant; positivity
      dsimp only [G,D]; rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.1]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul ab (adj u hu.1)
        (mul_nonneg hV.le (norm_nonneg _)) pos) (sq_nonneg u)]
  have idt := marked_adjoint_identity q a K (fun _=>0) continuous_const (fun t=>by
    simpa [M,Q] using markedGaussianAdjoint_deriv M Q t)
  simp only [mul_zero,intervalIntegral.integral_zero,sub_zero] at idt
  change K 0=F a*K a+(∫u in (0:ℝ)..a,F u)+(∫u in (0:ℝ)..a,G u) at idt
  have tri := (norm_add_le (F a*K a+∫u in (0:ℝ)..a,F u) (∫u in (0:ℝ)..a,G u)).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [←idt] at tri
  change 85/100≤V*‖K 0‖ at sector
  change B*(1/38+k)+121/200*min 1 ((68/25)*A/(1+A))<85/100 at test
  linarith only [sector,mul_le_mul_of_nonneg_left tri hV.le,boundary,prim,cubic,test]

end Borcea.ScaledDrift
