import Borcea.EndpointOuterShapeQuadrature

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory

/-- Bounds for reciprocal mass k, physical distance per normalized time,
segment time per normalized time, normalized real drift and angular energy. -/
structure Row where
  lo : ℚ
  hi : ℚ
  rho : ℚ
  time : ℚ
  drift : ℚ
  angle : ℚ
  deriving DecidableEq

def neg (q : ℚ) := (SmallMassGrid.negExp (q/2))^2

private theorem neg_sound (q : ℚ) (hq : 0≤q) : Real.exp (-(q:ℝ))≤(neg q:ℝ) := by
  have H := pow_le_pow_left₀ (Real.exp_nonneg _) (SmallMassGrid.negExp_sound (q/2) (by positivity)) 2
  rw [←Real.exp_nat_mul] at H
  dsimp only [neg];push_cast
  apply (le_of_eq _).trans H
  congr 1;push_cast;ring

def maxU (b : Row) (h : ℚ) := min (3/2) (b.rho*h)
def maxTime (b : Row) (h : ℚ) := min (1/4) (b.time*h)
def shapeStep (b : Row) (l h : ℚ) := neg (l^2/(2*(1+maxU b h)))/(1-maxTime b h)
def curve (u : ℚ) := 1/2-u*(1/3+u/(4*(1-u)))
def signedStep (b : Row) (l h : ℚ) :=
  let u := maxU b h
  let d := 1-b.angle*u
  if 0≤d ∧ 0≤curve u ∧ u<1 then neg (b.drift*l*d+b.lo*l^2*curve u)/(1-u)
  else shapeStep b l h
def linearStep (b : Row) (l h : ℚ) :=
  let e := b.drift*l-b.hi*h^2/2
  if 0≤e then (5/3)*neg e else shapeStep b l h
def step (b : Row) (j : ℕ) :=
  let l := node j
  let h := node (j+1)
  min (shapeStep b l h) (min (signedStep b l h) (linearStep b l h))
def price (b : Row) (p : ℕ) := ∑j∈Finset.range 66,area p j*step b j

private theorem curve_mono {u v : ℝ} (un : 0≤u) (uv : u≤v) (v1 : v<1) :
    v*(1/3+v/(4*(1-v)))≥u*(1/3+u/(4*(1-u))) := by
  have vn := un.trans uv
  have u1 := uv.trans_lt v1
  have frac : u/(4*(1-u))≤v/(4*(1-v)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [uv]
  exact mul_le_mul uv (add_le_add_right frac _)
    (by positivity [show 0≤4*(1-u) by linarith]) vn

/-- Local logarithmic series with physical time and moments standardized by
the square root of m*a. -/
theorem local_scaled {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a t x u W X J k R ρ ang : ℝ} (hu : 0≤u) (hu1 : u<1) (hut : a*t=u)
    (hw : ∑j,‖q j‖^2=W) (wp : 0<W) (hr : ∑j,(q j).re=X)
    (hc : ∑j,(q j^2).re=W-2*J) (hj : J≤ang*X)
    (kx : ρ^2*W=k) (rx : ρ*X=R) (ux : u=ρ*x) :
    directMajorant q a t/W ≤
      Real.exp (-(R*x*(1-ang*u)+k*x^2*(1/2-u*(1/3+u/(4*(1-u))))))/(1-u) := by
  have P := middle_signed_product_price q hq hu hu1 hw hr
    (C:=(W-2*J)/W) (by rw [div_mul_cancel₀ _ wp.ne',hc])
  rw [div_mul_cancel₀ _ wp.ne'] at P
  have expBound : -X*u-u^2/2*(W-2*J)+u^3/3*W+u^4/(4*(1-u))*W ≤
      -(R*x*(1-ang*u)+k*x^2*(1/2-u*(1/3+u/(4*(1-u))))) := by
    have h := mul_le_mul_of_nonneg_left hj (sq_nonneg u)
    rw [←rx,←kx]
    calc
      _ ≤ -X*u-u^2/2*(W-2*(ang*X))+u^3/3*W+u^4/(4*(1-u))*W := by nlinarith only [h]
      _ = _ := by rw [ux];ring
  have H := middle_deleted_price_of_full q hq hu hu1 hut hw (P.trans (Real.exp_le_exp.mpr expBound))
  exact (div_le_iff₀ wp).mpr (by linarith only [H])

structure Physical (b : Row) (u t x W R k : ℝ) : Prop where
  lower : 0≤(b.lo:ℝ)
  upper : k≤b.hi
  mass : (b.lo:ℝ)≤k
  angular : 0≤(b.angle:ℝ)
  realpos : 0≤(b.drift:ℝ)
  realle : (b.drift:ℝ)≤R
  mark : 0≤u
  t0 : 0≤t
  t1 : t≤1/4
  uMax : u≤3/2
  time : t≤(b.time:ℝ)*x
  width : u≤(b.rho:ℝ)*x
  rhop : 0≤(b.rho:ℝ)
  timep : 0≤(b.time:ℝ)
  weight : 0<W

theorem price_point (b : Row) (j : ℕ) {u t x W R k F : ℝ}
    (ph : Physical b u t x W R k)
    (xl : (node j:ℝ)≤x) (xu : x≤(node (j+1):ℝ))
    (sh : F≤Real.exp (-x^2/(2*(1+u)))/(1-t))
    (sq : F≤Real.exp (1/2-R*x+k*x^2/2))
    (lc : u<1 → F≤Real.exp (-(R*x*(1-(b.angle:ℝ)*u)+k*x^2*
      (1/2-u*(1/3+u/(4*(1-u))))))/(1-u)) : F≤(step b j:ℝ) := by
  let l := node j
  let h := node (j+1)
  let U := maxU b h
  let T := maxTime b h
  have ul : u≤(U:ℝ) := by
    dsimp [U,maxU];push_cast
    exact le_min ph.uMax (ph.width.trans (mul_le_mul_of_nonneg_left xu ph.rhop))
  have tl : t≤(T:ℝ) := by
    dsimp [T,maxTime];push_cast
    exact le_min ph.t1 (ph.time.trans (mul_le_mul_of_nonneg_left xu ph.timep))
  have t1 : (T:ℝ)≤1/4 := by dsimp [T,maxTime];push_cast;apply min_le_left
  have lp : (0:ℝ)≤l := by dsimp [l,node];split_ifs <;> positivity
  have xp := lp.trans xl
  have up := ph.mark.trans ul
  have kp := ph.lower.trans ph.mass
  have rp := ph.realpos.trans ph.realle
  have l2 := pow_le_pow_left₀ lp xl 2
  have h2 := pow_le_pow_left₀ xp xu 2
  have shb : F≤(shapeStep b l h:ℝ) := by
    let E := l^2/(2*(1+U))
    have cmp : (E:ℝ)≤x^2/(2*(1+u)) := by
      dsimp only [E];push_cast
      exact div_le_div₀ (sq_nonneg _) l2 (by linarith only [ph.mark]) (by linarith only [ul])
    have E0 : 0≤E := by
      have u0 : 0≤U := Rat.cast_nonneg (K:=ℝ) |>.mp up
      dsimp only [E];positivity
    have ep := (Real.exp_le_exp.mpr (neg_le_neg cmp)).trans (neg_sound E E0)
    change _≤((neg E/(1-T):ℚ):ℝ)
    push_cast
    exact sh.trans (div_le_div₀ ((Real.exp_nonneg _).trans ep) (by simpa only [neg_div] using ep)
      (by linarith only [t1]) (by linarith only [tl]))
  change _≤((min (shapeStep b l h) (min (signedStep b l h) (linearStep b l h)):ℚ):ℝ)
  push_cast
  refine le_min shb (le_min ?_ ?_)
  · dsimp only [signedStep]; split_ifs with ok
    · obtain ⟨d0,c0,u1⟩ := ok
      change U<1 at u1
      have up1 : (U:ℝ)<1 := by exact_mod_cast u1
      have u1' := ul.trans_lt up1
      have d0' : (0:ℝ)≤1-(b.angle:ℝ)*(U:ℝ) := by exact_mod_cast d0
      have d := mul_le_mul_of_nonneg_left ul ph.angular
      have c0' : (0:ℝ)≤(curve U:ℝ) := Rat.cast_nonneg.mpr c0
      have cv : (curve U:ℝ)≤1/2-u*(1/3+u/(4*(1-u))) := by
        dsimp [curve];push_cast;linarith only [curve_mono ph.mark ul up1]
      have lhs := mul_le_mul (mul_le_mul ph.realle xl lp rp) (by linarith only [d] :
        1-(b.angle:ℝ)*(U:ℝ)≤1-(b.angle:ℝ)*u) d0' (mul_nonneg rp xp)
      have rhs := mul_le_mul (mul_le_mul ph.mass l2 (sq_nonneg _) kp) cv c0'
        (mul_nonneg kp (sq_nonneg _))
      let E := b.drift*l*(1-b.angle*U)+b.lo*l^2*curve U
      have e0 : 0≤E := by
        have bl : 0≤b.lo := Rat.cast_nonneg (K:=ℝ) |>.mp ph.lower
        have br : 0≤b.drift := Rat.cast_nonneg (K:=ℝ) |>.mp ph.realpos
        have ln : 0≤l := Rat.cast_nonneg (K:=ℝ) |>.mp lp
        dsimp only [E];positivity
      have cmp : (E:ℝ)≤R*x*(1-(b.angle:ℝ)*u)+k*x^2*(1/2-u*(1/3+u/(4*(1-u)))) := by
        dsimp only [E];push_cast;linarith only [lhs,rhs]
      change _ ≤ ((neg E/(1-U):ℚ):ℝ)
      push_cast
      exact (lc u1').trans (div_le_div₀ ((Real.exp_nonneg _).trans (neg_sound E e0))
        ((Real.exp_le_exp.mpr (neg_le_neg cmp)).trans (neg_sound E e0))
        (by linarith only [up1]) (by linarith only [ul]))
    · exact shb
  · dsimp only [linearStep];split_ifs with ok
    · let E := b.drift*l-b.hi*h^2/2
      have d := mul_le_mul ph.realle xl lp rp
      have c := mul_le_mul ph.upper h2 (sq_nonneg _) (kp.trans ph.upper)
      have cmp : 1/2-R*x+k*x^2/2≤1/2-(E:ℝ) := by
        dsimp only [E];push_cast;linarith only [d,c]
      have expHalf : Real.exp (1/2:ℝ)≤5/3 := by
        apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num)
        rw [←Real.exp_nat_mul];norm_num;linarith only [Real.exp_one_lt_d9]
      have e := sq.trans (Real.exp_le_exp.mpr cmp)
      rw [sub_eq_add_neg,Real.exp_add] at e
      change _≤((5/3*neg E:ℚ):ℝ)
      push_cast
      exact e.trans (mul_le_mul expHalf (neg_sound E ok) (Real.exp_nonneg _) (by norm_num))
    · exact shb

end Borcea.EndpointShape
