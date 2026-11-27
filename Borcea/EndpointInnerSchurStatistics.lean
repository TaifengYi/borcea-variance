import Borcea.EndpointAngularSchur
import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointMiddleGaussian

namespace Borcea
open BorceaVariance

/-- Constraints on the scaled mean and the imaginary second moment on the inner moderate annulus. -/
structure InnerSchurStats (a X g j : ℝ) : Prop where
  radius : 6*g≤a*X
  angular : ∀ l A G t : ℝ, 0≤l → l≤a → a≤A → g≤G → 0≤t → t≤j →
    j*l*X≤G*(2+A^2/2+2*A*(1-9/10*t)) ∧ 6*j≤2+A^2/2+2*A*(1-9/10*t)

theorem EndpointViolation.inner_schur_stats {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : a≤2/5) (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    let W := ∑ k,‖q k‖^2
    let R := ∑ k,(q k).re
    let J := ∑ k,(q k).im^2
    InnerSchurStats a (Real.sqrt W) (R/Real.sqrt W) (J/W) := by
  intro q W R J
  let X := Real.sqrt W
  let g := R/X
  let j := J/W
  have ap := v.radius_pos
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm q
  have mr : R=(m:ℝ)*(mean q).re := by change R=(m:ℝ)*(R/(m:ℝ));field_simp
  have s := v.ratio_second_moment_floor hm ζ hζ (u:=1/6) (t:=19/20) ha
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [scale])
  change (19/20:ℝ)^2≤secondMoment q at s
  have floor : 9/10*(m:ℝ)≤W := by rw [ww]; nlinarith only [mul_le_mul_of_nonneg_left s mp.le,mp.le]
  have wp : 0<W := by linarith only [floor,mp]
  have xp : 0<X := Real.sqrt_pos.mpr wp
  have gx : g*X=R := div_mul_cancel₀ _ xp.ne'
  have jw : j*W=J := div_mul_cancel₀ _ wp.ne'
  have xx : X^2=W := Real.sq_sqrt wp.le
  have jp0 : 0≤J := Finset.sum_nonneg fun k _=>sq_nonneg _
  have jp : 0≤j := div_nonneg jp0 wp.le
  have ju : j≤1 := by
    apply (div_le_one wp).mpr
    exact Finset.sum_le_sum (fun k _=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (q k)) 2)
  have rr : 0≤R := by
    have h := (v.gaussian_reciprocal_moments hm ζ hζ).2.2.1
    simpa only [Complex.re_sum] using h
  have gp : 0≤g := div_nonneg rr xp.le
  change 6*(mean q).re≤a*secondMoment q at scale
  have mod : 6*R≤a*W := by rw [mr,ww]; nlinarith only [mul_le_mul_of_nonneg_left scale mp.le]
  have rad : 6*g≤a*X := by
    apply (mul_le_mul_iff_left₀ xp).mp
    nlinarith only [mod,gx,congrArg (fun t:ℝ=>a*t) xx]
  refine ⟨rad,?_⟩
  intro l A G t lp la aA gG tp tj
  let S := 2+A^2/2+2*A*(1-9/10*t)
  have h1 : 9/10*t≤1 := by linarith only [tj,ju,tp]
  have Sp : 0≤S := by dsimp only [S]; nlinarith only [sq_nonneg A,mul_nonneg (ap.le.trans aA) (sub_nonneg.mpr h1)]
  have hlo : 9/10*t*(m:ℝ)≤J := by
    nlinarith only [mul_le_mul_of_nonneg_left floor tp,mul_le_mul_of_nonneg_right tj wp.le,jw]
  have q1 (k : Fin m) : ‖q k‖≤1 := by
    have h : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ k)⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots h)).le)
  have as : a*J≤R*S := by
    by_cases hJ : J=0
    · rw [hJ,mul_zero];exact mul_nonneg rr Sp
    have h := schur_angular_drift q q1 ap (lt_of_le_of_ne jp0 (Ne.symm hJ))
      (show 0≤9/10*t by positivity) h1 hlo rr (v.segment_factor_budget hm ζ hζ ap.le le_rfl) rfl rfl
    apply h.trans (mul_le_mul_of_nonneg_left _ rr)
    dsimp [S];nlinarith only [pow_le_pow_left₀ ap.le aA 2,mul_le_mul_of_nonneg_right aA (sub_nonneg.mpr h1)]
  have as' : a*j*X≤g*S := by
    apply (mul_le_mul_iff_left₀ xp).mp
    calc
      a*j*X*X = a*J := by rw [←jw,←xx];ring
      _ ≤ R*S := as
      _ = g*S*X := by rw [←gx];ring
  constructor
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left la jp) xp.le).trans
      (by rw [mul_comm j a]; exact as'.trans (mul_le_mul_of_nonneg_right gG Sp))
  · change 6*j≤S
    apply (mul_le_mul_iff_left₀ (mul_pos ap xp)).mp
    nlinarith only [as',mul_le_mul_of_nonneg_right rad Sp]

end Borcea
