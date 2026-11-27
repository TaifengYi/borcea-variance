import Borcea.EndpointOuterPadeStep
import Borcea.EndpointOuterPadeWeight

namespace Borcea.OuterPade
open BorceaVariance MeasureTheory Set

/-- Standardized quantities needed to evaluate the early segment on one box. -/
structure Scaled {m : ℕ} (q : Fin m→ℂ) (a : ℝ) (b : Box) (v : Constants)
    (S ρ k R : ℝ) : Prop where
  Sp : 0<S
  SS : S^2=(m:ℝ)*a
  ρp : 0<ρ
  ρS : ρ*S=a
  mass : ρ^2*(∑j,‖q j‖^2)=k
  drift : ρ*(∑j,(q j).re)=R
  wp : 0<∑j,‖q j‖^2
  hρ : ρ≤v.rho
  htime : 1/S≤(v.time:ℝ)
  kl : (b.kl:ℝ)≤k
  ku : k≤(b.ku:ℝ)
  k0 : 0≤(b.kl:ℝ)
  d0 : 0≤(rate b v:ℝ)
  dR : (rate b v:ℝ)≤R
  jHi : 2*(∑j,(q j).im^2)≤(1-(curve b:ℝ))*(∑j,‖q j‖^2)

theorem node_nonneg (j : ℕ) : (0:ℝ)≤(node j:ℝ) := by
  unfold node;split_ifs <;> positivity

theorem step_nonneg (b : Box) (v : Constants) (j : ℕ) : 0≤step b v j := by
  have t : timeMax v (node (j+1))≤1/4 := min_le_left _ _
  have sh : 0≤shapeStep v (node j) (node (j+1)) := by
    unfold shapeStep EndpointShape.neg
    exact div_nonneg (sq_nonneg _) (by linarith only [t])
  unfold step
  dsimp only
  split_ifs with g
  · exact le_min sh (div_nonneg (sq_nonneg _) (by linarith only [g.1]))
  · exact sh

theorem physical_step {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (V : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/2≤a) (hA : a≤6) (b : Box) (v : Constants) {S ρ k R : ℝ}
    (f : Scaled (reciprocalFamily a ζ) a b v S ρ k R) (j : ℕ) {x : ℝ}
    (lx : (node j:ℝ)≤x) (xh : x≤(node (j+1):ℝ)) (xt : x≤S*(1/4)) :
    let q := reciprocalFamily a ζ
    directMajorant q a (x/S)/(∑j,‖q j‖^2)≤(step b v j:ℝ) := by
  intro q
  let W := ∑j,‖q j‖^2
  let t := x/S
  let u := a*t
  let X := ∑j,(q j).re
  let J := ∑j,(q j).im^2
  have ap := V.radius_pos
  have x0 := (node_nonneg j).trans lx
  have tp : 0≤t := div_nonneg x0 f.Sp.le
  have t1 : t≤1/4 := (div_le_iff₀ f.Sp).mpr (by linarith only [xt])
  have ts : t*S=x := div_mul_cancel₀ _ f.Sp.ne'
  have un : 0≤u := mul_nonneg ap.le tp
  have xu : u=ρ*x := by dsimp only [u];rw [←ts,←f.ρS];ring
  have um : u≤(uMax v (node (j+1)):ℝ) := by
    dsimp only [uMax];push_cast
    apply le_min
    · exact (mul_le_mul hA t1 tp (by norm_num)).trans_eq (by norm_num)
    · rw [xu]
      exact mul_le_mul f.hρ xh x0 (f.ρp.le.trans f.hρ)
  have tm : t≤(timeMax v (node (j+1)):ℝ) := by
    dsimp only [timeMax];push_cast
    apply le_min t1
    change x/S≤_
    rw [div_eq_inv_mul]
    exact mul_le_mul (by simpa only [one_div] using f.htime) xh x0 ((div_nonneg zero_le_one f.Sp.le).trans f.htime)
  have qn (j : Fin m) : ‖q j‖≤1 := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    have far : 1<‖(a:ℂ)-ζ j‖ := by
      simpa only [V.mark_eq,dist_eq_norm] using V.outside _ (Polynomial.isRoot_of_mem_roots mem)
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ far.le)
  have ss : (m:ℝ)*a*t^2=x^2 := by rw [←f.SS,←ts];ring
  have shape := (EndpointShape.initial_quarter_pade hm V ζ hζ (by linarith only [ha]) hA tp t1).2
  have sh : directMajorant q a t/W≤Real.exp (-(x^2*EndpointShape.padeCurve u))/(1-t) := by
    apply (div_le_iff₀ f.wp).mpr
    change directMajorant q a t≤W*(Real.exp (-((m:ℝ)*a*t^2)*EndpointShape.padeCurve u)/(1-t)) at shape
    rw [ss] at shape
    simpa only [neg_mul,mul_comm W] using shape
  apply step_upper b v j lx xh f.kl f.ku f.k0 f.d0 f.dR un um tm sh
  intro hu
  have qre := (V.gaussian_reciprocal_moments hm ζ hζ).2.2.2.2.1
  exact signed_scaled q qn un hu rfl rfl f.wp rfl (by rw [←Complex.re_sum]; exact qre)
    f.jHi f.mass f.drift xu

/-- Integrate a nonnegative continuous factor multiplying the deleted product.
The same kernel proof prices the direct and Gaussian-adjoint moments. -/
theorem scaled_budget {m : ℕ} (hm : 0<m) (mhi : m≤10000) {z : Fin (m+1)→ℂ}
    {i : Fin (m+1)} {a : ℝ} (V : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/2≤a) (hA : a≤6) (b : Box) (v : Constants) {S ρ k R : ℝ}
    (f : Scaled (reciprocalFamily a ζ) a b v S ρ k R)
    (p : ℕ) (G : ℝ→ℝ) (contG : Continuous G) (Z : ℕ→ℚ) (zn : ∀j,0≤Z j)
    (gc : ∀j<130,∀x:ℝ,(node j:ℝ)≤x → x≤(node (j+1):ℝ) → x≤S*(1/4) →
      G (x/S)≤Z j) :
    let q := reciprocalFamily a ζ
    S^(p+1)*(∫t in (0:ℝ)..1/4,t^p*(directMajorant q a t*G t))/(∑j,‖q j‖^2)≤
      ((∑j∈Finset.range 130,area p j*(step b v j*Z j):ℚ):ℝ) := by
  intro q
  let W := ∑j,‖q j‖^2
  let F (x : ℝ) := directMajorant q a (x/S)*G (x/S)/W
  have cF : Continuous F := by dsimp only [F];unfold directMajorant;fun_prop
  have t0 : 0≤S*(1/4) := by positivity [f.Sp]
  have t64 : S*(1/4)≤64 := by
    have h := mul_le_mul (show (m:ℝ)≤10000 by exact_mod_cast mhi) hA V.radius_pos.le (by norm_num : (0:ℝ)≤10000)
    nlinarith only [f.SS,h,sq_nonneg (S-256)]
  have H := truncated_quadrature p F cF (fun j=>step b v j*Z j) t0 t64
    (fun j _=>mul_nonneg (step_nonneg _ _ _) (zn j)) (by
      intro j hj x lx xh xt
      have d := physical_step hm V ζ hζ ha hA b v f j lx xh xt
      change directMajorant q a (x/S)/W≤_ at d
      dsimp only [F];push_cast
      rw [show directMajorant q a (x/S)*G (x/S)/W=(directMajorant q a (x/S)/W)*G (x/S) by ring]
      exact (mul_le_mul_of_nonneg_left (gc j hj x lx xh xt)
        (div_nonneg (by unfold directMajorant;positivity) f.wp.le)).trans
        (mul_le_mul_of_nonneg_right d (Rat.cast_nonneg.mpr (zn j))))
  rw [EndpointShape.scaled_integral p (fun t=>directMajorant q a t*G t) f.Sp.ne' (1/4)]
  rw [←intervalIntegral.integral_div]
  apply le_trans _ H
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro x _;dsimp only [F];ring

end Borcea.OuterPade
