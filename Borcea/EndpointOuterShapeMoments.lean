import Borcea.EndpointOuterShapePrices

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory

structure Fits (b : Row) (k rho invS R X J : ℝ) : Prop where
  lo : 0≤(b.lo:ℝ)
  kLo : (b.lo:ℝ)≤k
  kHi : k≤(b.hi:ℝ)
  width : rho≤(b.rho:ℝ)
  time : invS≤(b.time:ℝ)
  ang : 0≤(b.angle:ℝ)
  imag : J≤(b.angle:ℝ)*X
  real0 : 0≤(b.drift:ℝ)
  realLo : (b.drift:ℝ)≤R

/-- The two first-quarter integral budgets corresponding to a scalar row. -/
theorem initial_moments {m : ℕ} (hm : 299≤m) (hm1 : m≤10000)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 2≤a) (hA : a≤6) (b : Row) :
    let q := reciprocalFamily a ζ
    let S := Real.sqrt ((m:ℝ)*a)
    let W := ∑j,‖q j‖^2
    let X := ∑j,(q j).re
    let J := ∑j,(q j).im^2
    let k := a*secondMoment q
    let ρ := a/S
    Fits b k ρ (1/S) (ρ*X) X J →
    a^2*(∫t in (0:ℝ)..1/4,t*directMajorant q a t)≤((b.hi*price b 1:ℚ):ℝ) ∧
    a^3*(∫t in (0:ℝ)..1/4,t^2*directMajorant q a t)≤((b.hi*b.rho*price b 2:ℚ):ℝ) := by
  intro q S W X J k ρ fit
  let s := secondMoment q
  let R := ρ*X
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have SS : S^2=(m:ℝ)*a := Real.sq_sqrt (by positivity)
  have sp : 0<S := Real.sqrt_pos.mpr (mul_pos hmp hp)
  have ρp : 0<ρ := div_pos hp sp
  have ρS : ρ*S=a := div_mul_cancel₀ _ sp.ne'
  have Wms : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  obtain ⟨_,mass,_,_,cRe,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change (m:ℝ)≤(1+a)^2*W at mass
  have wp : 0<W := by by_contra! h;nlinarith only [mass,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+a)) h,hmp]
  have kk : ρ^2*W=k := by
    dsimp only [ρ,k]
    rw [div_pow,SS,Wms]
    field_simp
    rfl
  have qn j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    have hf : 1<‖(a:ℂ)-ζ j‖ := by
      simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ hf.le)
  let F (x:ℝ) := directMajorant q a (x/S)/W
  have cont : Continuous F := by dsimp [F];unfold directMajorant;fun_prop
  have t0 : 0≤S*(1/4) := by positivity
  have t64 : S*(1/4)≤64 := by
    have h := mul_le_mul (show (m:ℝ)≤10000 by exact_mod_cast hm1) hA hp.le (by norm_num : (0:ℝ)≤10000)
    nlinarith only [SS,h,sq_nonneg (S-256)]
  have point (j : ℕ) (x:ℝ) (x0 : 0≤x) (lx : (node j:ℝ)≤x) (xh : x≤(node (j+1):ℝ))
      (xt : x≤S*(1/4)) : F x≤(step b j:ℝ) := by
    let t := x/S
    let u := a*t
    have tp : 0≤t := div_nonneg x0 sp.le
    have t1 : t≤1/4 := (div_le_iff₀ sp).mpr (by linarith only [xt])
    have xu : u=ρ*x := by dsimp [u,t,ρ];ring
    have ts : t*S=x := div_mul_cancel₀ _ sp.ne'
    have un : 0≤u := mul_nonneg hp.le tp
    have hk : k=a*s := rfl
    have idM : (m:ℝ)*(mean q).re=X := by
      change (m:ℝ)*(X/(m:ℝ))=X;field_simp
    have Xut : X*u=R*x := by dsimp only [R];rw [xu];ring
    have ss2 : (m:ℝ)*a*t^2=x^2 := by rw [←SS,←ts];ring
    have kw : u^2*W=k*x^2 := by rw [xu,←kk];ring
    have hw := initial_quarter hm0 v ζ hζ ha hA tp t1
    have shp : F x≤Real.exp (-x^2/(2*(1+u)))/(1-t) := by
      apply (div_le_iff₀ wp).mpr
      have H := hw.2
      change directMajorant q a t≤W*(Real.exp (-((m:ℝ)*a*t^2)/(2*(1+u)))/(1-t)) at H
      rw [ss2] at H;linarith only [H]
    have qexp := direct_majorant_weighted_quadratic hm0 q a t
    have expId : ((m:ℝ)/2)*(beta a (mean q) s t-1)= -R*x+k*x^2/2 := by
      dsimp only [beta]
      have H := congrArg (fun y:ℝ=>u*y) idM
      have V := congrArg (fun y:ℝ=>u^2*y) Wms
      dsimp only [u] at H Xut kw V
      nlinarith only [H,Xut,kw,V]
    have sqp : F x≤Real.exp (1/2-R*x+k*x^2/2) := by
      apply (div_le_iff₀ wp).mpr
      change _ ≤ (m:ℝ)*s*_ at qexp
      rw [←Wms,expId,←Real.exp_add] at qexp
      rw [show 1/2-R*x+k*x^2/2=1/2+(-R*x+k*x^2/2) by ring]
      linarith only [qexp]
    have ph : Physical b u t x W R k :=
      ⟨fit.lo,fit.kHi,fit.kLo,fit.ang,fit.real0,fit.realLo,un,tp,t1,
       by exact (mul_le_mul hA t1 tp (by norm_num)).trans_eq (by norm_num),
       by dsimp only [t];simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right fit.time x0,
       by rw [xu];exact mul_le_mul_of_nonneg_right fit.width x0,
       ρp.le.trans fit.width,(by positivity : 0≤1/S).trans fit.time,wp⟩
    apply price_point b j ph lx xh shp sqp
    intro ul1
    exact local_scaled q qn un ul1 rfl rfl wp rfl (by rw [←Complex.re_sum];exact cRe)
      fit.imag kk rfl xu
  have jnon (j : ℕ) : (0:ℝ)≤node j := by unfold node;split_ifs <;> positivity
  have positive (j:ℕ) (hj:j<66) : 0≤step b j := by
    have l0 := jnon j
    have st : (node j:ℝ)≤node (j+1) := by
      have G : ∀j:Fin 66,node j≤node (j+1:ℕ) := by decide +kernel
      exact_mod_cast G ⟨j,hj⟩
    unfold step signedStep linearStep shapeStep maxTime neg
    dsimp only
    have mt : min (1/4:ℚ) (b.time*node (j+1))≤1/4 := min_le_left _ _
    have den : 0≤1-min (1/4:ℚ) (b.time*node (j+1)) := by linarith only [mt]
    split_ifs <;> simp only [le_min_iff] <;> repeat' apply And.intro
    all_goals first | positivity | exact div_nonneg (sq_nonneg _) (by linarith)
  have bound (p : ℕ) := truncated_quadrature p F cont (step b) t0 t64 positive
    (fun j _ x lx xh xt=>point j x ((jnon j).trans lx) lx xh xt)
  have scaled (p:ℕ) :
      S^(p+1)*(∫t in (0:ℝ)..1/4,t^p*directMajorant q a t)/W≤(price b p:ℝ) := by
    have H := bound p
    rw [scaled_integral p (directMajorant q a) sp.ne' (1/4)]
    rw [←intervalIntegral.integral_div]
    apply le_trans _ H
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro x _;dsimp only [F];ring
  have ht (p:ℕ) : 0≤(price b p:ℝ) := by
    apply le_trans _ (scaled p)
    apply div_nonneg _ wp.le
    apply mul_nonneg (pow_nonneg sp.le _) (intervalIntegral.integral_nonneg (by norm_num) _)
    intro t ht
    exact mul_nonneg (pow_nonneg ht.1 _) (by unfold directMajorant;positivity)
  have a1 := (div_le_iff₀ wp).mp (scaled 1)
  have a2 := (div_le_iff₀ wp).mp (scaled 2)
  simp only [Nat.reduceAdd,pow_one] at a1 a2
  have mul1 := mul_le_mul_of_nonneg_left a1 (sq_nonneg ρ)
  have mul2 := mul_le_mul_of_nonneg_left a2 (pow_nonneg ρp.le 3)
  have id1 : ρ^2*S^2=a^2 := by rw [←mul_pow,ρS]
  have id2 : ρ^3*S^3=a^3 := by rw [←mul_pow,ρS]
  have idW : ρ^3*W=k*ρ := by rw [←kk];ring
  rw [←mul_assoc,id1] at mul1
  rw [←mul_assoc,id2] at mul2
  push_cast
  constructor
  · nlinarith only [mul1,congrArg (fun y:ℝ=>y*(price b 1:ℝ)) kk,
      mul_le_mul_of_nonneg_right fit.kHi (ht 1)]
  · nlinarith only [mul2,congrArg (fun y:ℝ=>y*(price b 2:ℝ)) idW,
      mul_le_mul_of_nonneg_right (mul_le_mul fit.kHi fit.width ρp.le
        (fit.lo.trans (fit.kLo.trans fit.kHi))) (ht 2)]

end Borcea.EndpointShape
