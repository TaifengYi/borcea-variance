import Borcea.EndpointOuterShapeAnalytic
import Borcea.EndpointExteriorDriftEnvelope

namespace Borcea.EndpointShape
open BorceaVariance

/-- Rational curvature from the logarithmic Padé bound on the increasing
shape-envelope endpoint, uniform in the entire radius-six disk. -/
noncomputable def padeCurve (u : ℝ) := (7+(2/3)*u)/(14*(1+(2/3)*u))

private theorem log_sub_quadratic {t : ℝ} (ht : 0≤t) (hu : t<1) :
    Real.log (1-t)≤-t-t^2/2 := by
  have p : 0<1-t := by linarith
  have r : 0≤t/(1-t) := div_nonneg ht p.le
  have H := Real.le_log_one_add_of_nonneg r
  rw [show 1+t/(1-t)=(1-t)⁻¹ by field_simp;ring,Real.log_inv] at H
  have eq : 2*(t/(1-t))/(t/(1-t)+2)=2*t/(2-t) := by
    field_simp [show 2-t≠0 by linarith];ring
  rw [eq] at H
  have h : t+t^2/2≤2*t/(2-t) := by
    rw [le_div_iff₀ (by linarith only [hu])]
    nlinarith only [pow_nonneg ht 3]
  linarith only [h,H]

private theorem pade_price {a t : ℝ} (ha : 2≤a) (hA : a≤6) (ht : 0≤t) (hh : t≤1/4) :
    let β := Real.log ((1+a*t)/(1-t))/((a+1)/a)
    Real.log (1-t)+β/a≤ -(a*t^2)*padeCurve (a*t) := by
  intro β
  let P := 1-t
  let H := 1+a*t
  have ap : 0<a := by linarith
  have p : 0<P := by dsimp [P];linarith
  have h : 0<H := by dsimp [H];positivity
  have hs : 1≤H := by dsimp only [H];linarith only [mul_nonneg ap.le ht]
  have wl : 0<a+1 := by positivity
  have id : (a+1)*(Real.log P+β/a)=a*Real.log P+Real.log H := by
    dsimp only [β]
    change (a+1)*(Real.log P+(Real.log (H/P)/((a+1)/a))/a)=_
    rw [Real.log_div h.ne' p.ne']
    field_simp;ring
  have lp := log_sub_quadratic ht (by linarith only [hh])
  change Real.log P≤_ at lp
  have lh := exterior_log_pade (mul_nonneg ap.le ht)
  change (a*t)^2/(2+(4/3)*(a*t))≤a*t-Real.log H at lh
  have ll := mul_le_mul_of_nonneg_left lp ap.le
  apply (mul_le_mul_iff_right₀ wl).mp
  rw [id]
  apply (show a*Real.log P+Real.log H≤a*(-t-t^2/2)+(a*t-(a*t)^2/(2+(4/3)*(a*t))) by
    linarith only [ll,lh]).trans
  have den : 0<2+(4/3)*(a*t) := by positivity
  have den' : 0<1+(2/3)*(a*t) := by positivity
  dsimp only [padeCurve]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hA)
    (mul_nonneg (mul_nonneg ap.le (pow_nonneg ht 3)) (by positivity : 0≤3+2*a*t))]

/-- Throughout the first quarter, all marked radii from two through six
have a quadratic exponential bound. The omitted-factor loss is at most
the reciprocal of one minus the segment time. -/
theorem initial_quarter_pade {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 2≤a) (hA : a≤6) {t : ℝ} (ht : 0≤t) (hh : t≤1/4) :
    let q := reciprocalFamily a ζ
    let E := -((m:ℝ)*a*t^2)*padeCurve (a*t)
    ‖originProduct q a t‖≤Real.exp E ∧
    directMajorant q a t≤(∑j,‖q j‖^2)*(Real.exp E/(1-t)) := by
  intro q E
  let β := Real.log ((1+a*t)/(1-t))/((a+1)/a)
  let b := Real.log (1-t)
  let w j := ‖ζ j‖/a
  obtain ⟨hs,hj⟩ := v.middle_shape_coordinates hm ζ hζ
  have bpos : 0≤β := by
    dsimp only [β]
    apply div_nonneg (Real.log_nonneg ((le_div_iff₀ (by linarith only [hh] : 0<1-t)).mpr ?_)) (by positivity)
    nlinarith only [mul_nonneg v.radius_pos.le ht,ht]
  have bounds := middle_shape_affine_products q w v.radius_pos bpos (fun j => (hj j).1) hs
    (t:=t) (b:=b) (fun j => by
      have H := outer_quarter_factor ((a:ℂ)*q j) ha hA (hj j).1 (hj j).2.1 (hj j).2.2 ht hh
      simpa only [w,mul_left_comm,mul_assoc] using H)
  have rate := mul_le_mul_of_nonneg_left (pade_price ha hA ht hh) (Nat.cast_nonneg (α:=ℝ) m)
  have rt : (m:ℝ)*(b+β/a)≤E := by
    change (m:ℝ)*(b+β/a)≤_ at rate
    apply rate.trans_eq
    dsimp only [E];ring
  refine ⟨bounds.1.trans (Real.exp_le_exp.mpr rt),bounds.2.trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have pt : 0<1-t := by linarith only [hh]
  rw [←Real.exp_log pt,←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  change _≤E-b
  linarith only [rt]

end Borcea.EndpointShape
