import Borcea.EndpointOuterPadeGrid

namespace Borcea.OuterPade
open BorceaVariance MeasureTheory

private theorem exp_upper (y : ℚ) (h : 0≤y) : Real.exp (-(y:ℝ))≤(EndpointShape.neg y:ℝ) := by
  have H := pow_le_pow_left₀ (Real.exp_nonneg _) (SmallMassGrid.negExp_sound (y/2) (by positivity)) 2
  rw [←Real.exp_nat_mul] at H
  dsimp only [EndpointShape.neg]; push_cast
  apply (le_of_eq _).trans H
  congr 1;push_cast;ring

private theorem pade_anti {u v : ℝ} (un : 0≤u) (hu : u≤v) :
    EndpointShape.padeCurve v≤EndpointShape.padeCurve u := by
  have vn := un.trans hu
  unfold EndpointShape.padeCurve
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hu]

private theorem curve_anti {u v c : ℝ} (un : 0≤u) (uv : u≤v) (v1 : v<1) :
    c/2-v*(1/3+v/(4*(1-v)))≤c/2-u*(1/3+u/(4*(1-u))) := by
  have vn := un.trans uv
  have u1 := uv.trans_lt v1
  have frac : u/(4*(1-u))≤v/(4*(1-v)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith only [uv]
  have h := mul_le_mul uv (add_le_add_right frac (1/3))
    (by positivity [show 0≤4*(1-u) by linarith]) vn
  linarith only [h]

/-- The signed local expansion retains the stated lower curvature for this
angular band. All quantities are in the square-root degree scaling. -/
theorem signed_scaled {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a t x u W X J k R ρ c : ℝ} (hu : 0≤u) (hu1 : u<1) (hut : a*t=u)
    (hw : ∑j,‖q j‖^2=W) (wp : 0<W) (hr : ∑j,(q j).re=X)
    (hc : ∑j,(q j^2).re=W-2*J) (hj : 2*J≤(1-c)*W)
    (kx : ρ^2*W=k) (rx : ρ*X=R) (ux : u=ρ*x) :
    directMajorant q a t/W≤Real.exp (-(R*x+k*x^2*(c/2-u*(1/3+u/(4*(1-u))))))/(1-u) := by
  have P := middle_signed_product_price q hq hu hu1 hw hr
    (C:=(W-2*J)/W) (by rw [div_mul_cancel₀ _ wp.ne',hc])
  rw [div_mul_cancel₀ _ wp.ne'] at P
  have e : -X*u-u^2/2*(W-2*J)+u^3/3*W+u^4/(4*(1-u))*W≤
      -(R*x+k*x^2*(c/2-u*(1/3+u/(4*(1-u))))) := by
    calc
      _ ≤ -X*u-u^2/2*(c*W)+u^3/3*W+u^4/(4*(1-u))*W := by
        nlinarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg u)]
      _ = _ := by rw [←kx,←rx,ux];ring
  have H := middle_deleted_price_of_full q hq hu hu1 hut hw (P.trans (Real.exp_le_exp.mpr e))
  exact (div_le_iff₀ wp).mpr (by linarith only [H])

theorem step_upper (b : Box) (v : Constants) (j : ℕ) {F x u t k D : ℝ}
    (lx : (node j:ℝ)≤x) (xh : x≤(node (j+1):ℝ))
    (kl : (b.kl:ℝ)≤k) (kh : k≤(b.ku:ℝ)) (k0 : 0≤(b.kl:ℝ))
    (d0 : 0≤(rate b v:ℝ)) (d1 : (rate b v:ℝ)≤D) (un : 0≤u)
    (uu : u≤(uMax v (node (j+1)):ℝ)) (tu : t≤(timeMax v (node (j+1)):ℝ))
    (sh : F≤Real.exp (-(x^2*EndpointShape.padeCurve u))/(1-t))
    (lc : u<1 → F≤Real.exp (-(D*x+k*x^2*((curve b:ℝ)/2-u*(1/3+u/(4*(1-u))))))/(1-u)) :
    F≤(step b v j:ℝ) := by
  let l := node j
  let h := node (j+1)
  let U := uMax v h
  let T := timeMax v h
  have lp : (0:ℝ)≤(l:ℝ) := by dsimp [l,node];split_ifs <;> positivity
  have hp := (lp.trans lx).trans xh
  have up : (0:ℝ)≤(U:ℝ) := un.trans uu
  have tq : (T:ℝ)≤1/4 := by
    have H : T≤1/4 := min_le_left _ _
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using Rat.cast_le (K:=ℝ) |>.mpr H
  have tc : 0<1-(T:ℝ) := by linarith only [tq]
  have cu : (qPade U:ℝ)=EndpointShape.padeCurve (U:ℝ) := by unfold qPade EndpointShape.padeCurve;push_cast;rfl
  have c0 : 0≤(qPade U:ℝ) := by rw [cu];unfold EndpointShape.padeCurve;positivity
  have lxu := pow_le_pow_left₀ lp lx 2
  have xhu := pow_le_pow_left₀ (lp.trans lx) xh 2
  have shape : F≤(shapeStep v l h:ℝ) := by
    have ueq := pade_anti un uu
    have H := mul_le_mul lxu ueq (cu ▸ c0) (sq_nonneg x)
    have n : 0≤l^2*qPade U := mul_nonneg (sq_nonneg _) (by exact_mod_cast c0)
    have E := exp_upper _ n
    push_cast at E
    rw [cu] at E
    apply sh.trans
    dsimp only [shapeStep];push_cast
    exact div_le_div₀ ((Real.exp_nonneg _).trans E) ((Real.exp_le_exp.mpr (neg_le_neg H)).trans E) tc
      (by linarith only [tu])
  change F≤((if U<9/10 ∧ 0≤localRate b v l h then
    min (shapeStep v l h) (EndpointShape.neg (localRate b v l h)/(1-U)) else shapeStep v l h:ℚ):ℝ)
  by_cases good : U<9/10 ∧ 0≤localRate b v l h
  · rw [if_pos good,Rat.cast_min]
    apply le_min shape
    have U1 : (U:ℝ)<1 := by
      have z := Rat.cast_lt (K:=ℝ) |>.mpr good.1
      push_cast at z;linarith only [z]
    let C := localCurve (curve b) U
    have ca : (C:ℝ)≤(curve b:ℝ)/2-u*(1/3+u/(4*(1-u))) := by
      dsimp only [C,localCurve];push_cast
      exact curve_anti un uu U1
    have lwr := mul_le_mul kl lxu (sq_nonneg _) (k0.trans kl)
    have upp := mul_le_mul kh xhu (sq_nonneg _) ((k0.trans kl).trans kh)
    have bnd : (min (b.kl*l^2*C) (b.ku*h^2*C):ℝ)≤k*x^2*(C:ℝ) := by
      push_cast
      rcases le_total (0:ℝ) (C:ℝ) with pos|neg
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right lwr pos)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right upp neg)
    have qn : 0≤k*x^2 := mul_nonneg (k0.trans kl) (sq_nonneg _)
    have rateLe : (localRate b v l h:ℝ)≤D*x+k*x^2*((curve b:ℝ)/2-u*(1/3+u/(4*(1-u)))) := by
      dsimp only [localRate];push_cast at bnd ⊢
      exact add_le_add (mul_le_mul d1 lx lp (d0.trans d1)) (bnd.trans (mul_le_mul_of_nonneg_left ca qn))
    have E := exp_upper _ good.2
    push_cast
    exact (lc (uu.trans_lt U1)).trans (div_le_div₀ ((Real.exp_nonneg _).trans E)
      ((Real.exp_le_exp.mpr (neg_le_neg rateLe)).trans E) (by linarith only [U1]) (by linarith only [uu]))
  · rw [if_neg good]
    exact shape

end Borcea.OuterPade
