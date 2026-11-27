import Borcea.EndpointMiddleScaledAlternative
import Borcea.EndpointMiddleFloor3000
import Borcea.EndpointModerateFifteenSector
import Borcea.EndpointMiddleAdjointCells

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

theorem adjoint_bound {m : ℕ} (hm : 3000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ))
    (b : Box) {A k : ℝ} (hA : a≤A) (hAsec : (b.imag:ℝ)≤23/100 ∨ A≤3/20)
    (c0 : (b.imag:ℝ)<1/2) (lo : 0<(b.lo:ℝ)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let M := ∑j,q j
    let X := Real.sqrt W
    ∀ (_ : 0<W) (_ : (b.lo:ℝ)*X≤M.re) (_ : (∑j,(q j).im^2)≤(b.imag:ℝ)*W)
      (_ : (∫u in (0:ℝ)..a,u^2*directMajorant q u 1)≤k)
      (_ : (weight b:ℝ)*(31/1000+k)+9/5*A<85/100), False := by
  intro q W M X wp hL jI integral test
  let Q := ∑j,q j^2
  let B := (weight b:ℝ)
  let K := markedGaussianAdjoint M Q
  let V := X+‖M‖
  let F (u : ℝ) := originProduct q 1 u
  let G (u : ℝ) := (u:ℂ)^2*adjointCubic q u*K u
  let D (u : ℝ) := u^2*directMajorant q u 1
  have hm0 : 0<m := by omega
  have mr : (3000:ℝ)≤m := by exact_mod_cast hm
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hp := v.radius_pos
  have xp : 0<X := Real.sqrt_pos.mpr wp
  have xx : X^2=W := Real.sq_sqrt wp.le
  have hV : 0<V := add_pos_of_pos_of_nonneg xp (norm_nonneg _)
  have cc : 0<1-2*(b.imag:ℝ) := by linarith only [c0]
  have bval : B=1/(b.lo:ℝ)+1+1/(1-2*(b.imag:ℝ)) := by dsimp only [B,weight];push_cast;rfl
  have b0 : 0≤B := by rw [bval];positivity
  obtain ⟨wm,_,hR,_,curv,nQ,size⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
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
    · have h := v.moderate_fifteen_gaussian_sector (by omega) ha (hA.trans e) ζ hζ hd
      simpa [V,X,K,markedGaussianAdjoint,markedGaussianPhase,neg_add_rev,sub_eq_add_neg,add_comm] using h
  have adj (t : ℝ) (ht : 0≤t) : V*‖K t‖≤B := by
    have ht' : 0<M.re+0*Q.re := by simpa using rp
    have w := (markedGaussianAdjoint_cell_weight M Q (W:=W) hR qp (l:=0) (by norm_num) ht ht').trans (min_le_right _ _)
    simp only [zero_mul,add_zero] at w
    have f : X*(1/M.re)≤1/(b.lo:ℝ) := by
      rw [mul_one_div,div_le_div_iff₀ rp lo];linarith only [hL]
    have nq : ‖Q‖/Q.re≤1/(1-2*(b.imag:ℝ)) := by
      rw [div_le_div_iff₀ qp cc];nlinarith only [mul_le_mul_of_nonneg_right nQ cc.le,cq]
    apply w.trans
    rw [bval]
    change X*min _ (1/M.re)+1+‖Q‖/Q.re≤_
    linarith only [mul_le_mul_of_nonneg_left (min_le_right (Real.sqrt (Real.pi/(Q.re/2))/2) (1/M.re)) xp.le,f,nq]
  have hK : Continuous K := continuous_iff_continuousAt.mpr fun t => (markedGaussianAdjoint_deriv M Q t).continuousAt
  have hF (u : ℝ) : F u=∏ j,(1-(u:ℂ)*q j) := by simp [F,originProduct,QuadraticTangZhang.originProduct]
  have en : ‖F a‖≤31/1000 := by
    have eb := v.median_derivative_product_cap (by omega) ζ hζ
    let T := ∏j,‖(a:ℂ)-ζ j‖
    have prod : 1≤T := Finset.one_le_prod fun j _=>by
      have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
      simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
    have rt : 54≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [mr])
    change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*T)≤33/20 at eb
    have eq : F a=originProduct q a 1 := by simp [F,originProduct,QuadraticTangZhang.originProduct]
    rw [eq]
    nlinarith only [eb,mul_le_mul_of_nonneg_left (mul_le_mul rt prod zero_le_one
      (Real.sqrt_nonneg _)) (norm_nonneg (originProduct q a 1))]
  have boundary : V*‖F a*K a‖≤B*(31/1000) := by
    rw [norm_mul]
    nlinarith only [mul_le_mul en (adj a hp.le) (mul_nonneg hV.le (norm_nonneg _)) (by norm_num)]
  have prim : V*‖∫u in (0:ℝ)..a,F u‖≤9/5*A := by
    have phys := v.middle_full_primitive_radius hm0 ζ hζ
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a) at phys
    simp_rw [←hF] at phys
    have xxm : X≤(m:ℝ)/50 := (sq_le_sq₀ xp.le (by positivity)).mp
      (by nlinarith only [xx,wm,mul_le_mul_of_nonneg_right mr mp.le])
    have ss : 6*M.re≤a*W := by
      have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
      have rr : (m:ℝ)*(mean q).re=M.re := by rw [Complex.re_sum];change (m:ℝ)*(_/(m:ℝ))=_;field_simp
      rw [ww,←rr]
      nlinarith only [mul_le_mul_of_nonneg_left hd mp.le]
    have nm : ‖M‖≤58/100*(m:ℝ) := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [size,mul_le_mul_of_nonneg_left ss mp.le,mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left wm hp.le) mp.le,mul_nonneg hp.le (sq_nonneg (m:ℝ))])
    have ev : Real.exp (1-a)≤3 := (Real.exp_le_exp.mpr (by linarith only [hp] : 1-a≤1)).trans
      (by linarith only [Real.exp_one_lt_d9])
    have vv : V≤3/5*((m:ℝ)+1) := by dsimp only [V];linarith only [xxm,nm]
    nlinarith only [mul_le_mul_of_nonneg_right vv (norm_nonneg (∫u in (0:ℝ)..a,F u)),phys,
      mul_le_mul_of_nonneg_left ev hp.le,hA]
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
  change B*(31/1000+k)+9/5*A<85/100 at test
  linarith only [sector,mul_le_mul_of_nonneg_left tri hV.le,boundary,prim,cubic,test]

end Borcea.ScaledDrift

