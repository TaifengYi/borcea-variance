import Borcea.EndpointMidShapeSlopes

namespace Borcea.EndpointShape
open BorceaVariance

theorem mid_quarter_factor (A : ℂ) {a t w : ℝ} (ha : 3/2≤a) (hA : a≤6)
    (hw : 0≤w) (hr : ‖1-A‖=w*‖A‖) (hN : ‖A‖≤a)
    (ht : 0≤t) (hh : t≤1/4) :
    let β := Real.log ((1+a*t)/(1-t))/((a+1)/a)
    ‖1-(t:ℂ)*A‖≤Real.exp (Real.log (1-t)+β*w) := by
  intro β
  let P := 1-t
  let H := 1+a*t
  let w₀ := (a+1)/a
  have ap : 0<a := by linarith
  have p : 0<P := by dsimp [P];linarith
  have h : 0<H := by dsimp [H];positivity
  have w₀p : 0<w₀ := by dsimp [w₀];positivity
  have wa : w₀*a=a+1 := div_mul_cancel₀ _ ap.ne'
  have ep : Real.log P+β*w₀=Real.log H := by
    change Real.log P+(Real.log (H/P)/w₀)*w₀=_
    rw [div_mul_cancel₀ _ w₀p.ne',Real.log_div h.ne' p.ne'];ring
  obtain ⟨b0,lower,upper⟩ := mid_plane_slopes ha hA ht hh
  change 0≤β at b0
  change t≤P*β at lower
  change 2*H^2*β≤t*a^2*(w₀+17/20) at upper
  change _≤Real.exp (Real.log P+β*w)
  have hn := norm_sub_le (1:ℂ) ((t:ℂ)*A)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht] at hn
  by_cases high : w₀≤w
  · have lvl : ‖1-(t:ℂ)*A‖ ≤ H := by
      dsimp only [H];nlinarith only [hn,mul_le_mul_of_nonneg_left hN ht]
    apply lvl.trans
    rw [←Real.exp_log h,←ep]
    exact Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left high b0) _)
  let F := ‖1-(t:ℂ)*A‖
  have hF : 0≤F := norm_nonneg _
  have pol := middle_shape_factor_identity A (v:=t) hr
  change F^2=_ at pol
  by_cases small : w^2-1+t≤0
  · have wh : 0<1+w := by linarith
    have floor : 1/(1+w)^2≤‖A‖^2 := by
      rw [div_le_iff₀ (sq_pos_of_pos wh)]
      have s := pow_le_pow_left₀ zero_le_one (middle_shape_factor_radii A hr).1 2
      nlinarith only [s]
    have eq : 1-t+t*(w^2-1+t)*(1/(1+w)^2)=(1-t/(1+w))^2 := by field_simp;ring
    have cap : F ≤ 1-t/(1+w) := by
      apply (sq_le_sq₀ hF (by rw [sub_nonneg,div_le_one wh];linarith only [ht,hh,hw])).mp
      rw [←eq];linarith only [pol,mul_le_mul_of_nonpos_left floor (mul_nonpos_of_nonneg_of_nonpos ht small)]
    rw [Real.exp_add,Real.exp_log p]
    have pw : t*w/(1+w)≤t*w := div_le_self (mul_nonneg ht hw) (by linarith)
    have eq' : 1-t/(1+w)=P+t*w/(1+w) := by dsimp [P];field_simp;ring
    rw [eq'] at cap
    nlinarith only [cap,pw,mul_le_mul_of_nonneg_right lower hw,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β*w)) p.le]
  have wl : 17/20≤w := by
    by_contra! h'
    nlinarith only [pow_le_pow_left₀ hw h'.le 2,small,hh]
  have wup : 0≤w₀-w := by linarith
  have bnd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) hN 2)
    (mul_nonneg ht (le_of_not_ge small))
  have Hpol : H^2=1-t+t*(w₀^2-1+t)*a^2 := by dsimp [H,w₀];field_simp;ring
  have e : F^2≤H^2-(w₀-w)*(t*a^2*(w₀+w)) := by nlinarith only [pol,Hpol,bnd]
  have u : 2*H^2*β≤t*a^2*(w₀+w) := by
    nlinarith only [upper,mul_le_mul_of_nonneg_left wl (mul_nonneg ht (sq_nonneg a))]
  have cap : F^2≤H^2*Real.exp (2*(β*(w-w₀))) := by
    nlinarith only [e,mul_le_mul_of_nonneg_left u wup,mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (2*(β*(w-w₀)))) (sq_nonneg H)]
  apply (sq_le_sq₀ hF (Real.exp_pos _).le).mp
  have eq : Real.log P+β*w=Real.log H+β*(w-w₀) := by linarith only [ep]
  rw [eq,Real.exp_add,Real.exp_log h,mul_pow,←Real.exp_nat_mul]
  exact_mod_cast cap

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

private theorem pade_price {a t : ℝ} (ha : 3/2≤a) (hA : a≤6) (ht : 0≤t) (hh : t≤1/4) :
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

/-- Throughout the first quarter, all marked radii from three halves through six
have a quadratic exponential bound. The omitted-factor loss is at most
the reciprocal of one minus the segment time. -/
theorem mid_initial_quarter_pade {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/2≤a) (hA : a≤6) {t : ℝ} (ht : 0≤t) (hh : t≤1/4) :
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
      have H := mid_quarter_factor ((a:ℂ)*q j) ha hA (hj j).1 (hj j).2.1 (hj j).2.2 ht hh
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


#print axioms mid_initial_quarter_pade
end Borcea.EndpointShape
