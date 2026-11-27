import Borcea.EndpointCompactWideClosure
import Borcea.EndpointReciprocalSharpDecay

namespace Borcea
open Set MeasureTheory BorceaVariance

/-- Pointwise comparison for a finite integration window, retaining the real
linear damping separately at every evaluation point. -/
theorem finite_gaussian_product_bound (s : Multiset ℂ) (hs : ∀q∈s,‖q‖≤1)
    {u : ℝ} (hu : 0≤u) (hu1 : u<1) :
    let W := (s.map (fun q => ‖q‖^2)).sum
    let Q := (s.map (fun q => q^2)).sum
    let S := W*u^3/(3*(1-u))
    let A := -(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*Q
    let G := Real.exp (-s.sum.re*u-Q.re*u^2/2+S)
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod-Complex.exp A‖≤S*G ∧
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖≤G := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q
  let S := u^3/(3*(1-u))*W
  have he := gaussian_product_error s hu le_rfl hu1 hs
  obtain ⟨r,hr,hr'⟩ := gaussian_product_exponent s hu le_rfl hu1 hs
  change ‖(s.map (fun q => 1-(u:ℂ)*q)).prod-Complex.exp A‖≤S*Real.exp (A.re+S) at he
  change (s.map (fun q => 1-(u:ℂ)*q)).prod=Complex.exp (A+r) at hr
  change ‖r‖≤S at hr'
  have hA : A.re= -s.sum.re*u-Q.re*u^2/2 := by
    dsimp only [A]; rw [←Complex.ofReal_neg,←Complex.ofReal_pow,←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_div]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hS : S=W*u^3/(3*(1-u)) := by dsimp [S]; ring
  have hAz : A= -(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*Q := by dsimp [A]; push_cast; rfl
  dsimp only
  constructor
  · rw [hA,hS,hAz] at he; exact he
  · rw [hr,Complex.norm_exp,Complex.add_re,hA]
    exact Real.exp_le_exp.mpr (by dsimp only [W,Q] at hA hS ⊢; linarith only [Complex.re_le_norm r,hr',hS])

/-- The real-linear tangent to the strictly damped Gaussian gives an
explicit tail bound at any positive comparison radius. -/
theorem finite_gaussian_far_bound (M Q : ℂ) {h : ℝ} (hh : 0<h) (hM : 0≤M.re) (hQ : 0<Q.re) :
    ‖∫u : ℝ in Ioi h,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ ≤
      Real.exp (-h*M.re-Q.re*h^2/2)/(M.re+h*Q.re) := by
  let d := M.re+h*Q.re
  let k := Q.re*h^2/2
  have hd : 0<d := add_pos_of_nonneg_of_pos hM (mul_pos hh hQ)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  have hb (u : ℝ) (_ : u∈Ioi h) : ‖F u‖≤Real.exp k*Real.exp (-d*u) := by
    dsimp only [F]; rw [Complex.norm_exp,←Complex.ofReal_neg,←Real.exp_add,Real.exp_le_exp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    dsimp [d,k]
    nlinarith only [mul_nonneg hQ.le (sq_nonneg (u-h))]
  have hi := MeasureTheory.norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) h).const_mul (Real.exp k))
    (ae_restrict_of_forall_mem measurableSet_Ioi hb)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hd),neg_div_neg_eq,←mul_div_assoc,←Real.exp_add] at hi
  exact hi.trans_eq (by dsimp [k,d]; congr 2; ring)

/-- The signed median penalty is convex in the displacement, so its
entire outward integral is bounded by a single exponential tangent. -/
theorem reciprocal_segment_tail {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a h W X : ℝ} (hh : 0<h) (ha : h≤a) (hW : W=∑j,‖q j‖^2)
    (hX : X=∑j,(q j).re) (hpos : 0≤X)
    (hseg : ∀u, h≤u→u≤a→∑j,‖1-(u:ℂ)*q j‖≤m)
    (hd : 0<(W*h^2+2*W*h-2*X)/(2*(1+h)^2)) :
    let C := (W*h^2-2*X*h)/(2*(1+h))
    let D := (W*h^2+2*W*h-2*X)/(2*(1+h)^2)
    ‖∫u : ℝ in h..a,∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-C)/D := by
  let C := (W*h^2-2*X*h)/(2*(1+h))
  let D := (W*h^2+2*W*h-2*X)/(2*(1+h)^2)
  have hWp : 0≤W := by rw [hW]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0<D := hd
  let g (u : ℝ) := Real.exp (-C+D*h)*Real.exp (-D*u)
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hg (u : ℝ) (hu : u∈Ioc h a) : ‖∏j,(1-(u:ℂ)*q j)‖≤g u := by
    have hb := reciprocal_segment_decay q hq (hh.le.trans hu.1.le) (hseg u hu.1.le hu.2)
    rw [←hW,←hX] at hb
    apply hb.trans
    rw [show g u=Real.exp (-C+D*h-D*u) by dsimp [g]; rw [←Real.exp_add]; congr 1; ring,Real.exp_le_exp]
    have hhu : 0<1+h := by linarith only [hh]
    have hu0 : 0<1+u := by linarith only [hh,hu.1]
    have rem : (W*u^2-2*X*u)/(2*(1+u))-(C+D*(u-h)) =
        ((W+2*X)*(u-h)^2)/(2*(1+h)^2*(1+u)) := by dsimp [C,D]; field_simp; ring
    have hp : 0≤((W+2*X)*(u-h)^2)/(2*(1+h)^2*(1+u)) := by positivity
    rw [neg_div,show u^2*W-2*u*X=W*u^2-2*X*u by ring]
    nlinarith only [rem,hp]
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) ha (Filter.Eventually.of_forall hg)
    (hgc.intervalIntegrable h a)
  apply hi.trans
  rw [intervalIntegral.integral_of_le ha]
  have hgi : IntegrableOn g (Ioi h) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hD) h).const_mul _
  apply (setIntegral_mono_set hgi (ae_restrict_of_forall_mem measurableSet_Ioi (fun u _ => show 0≤g u by dsimp [g]; positivity))
    (Filter.Eventually.of_forall (fun _ hx => hx.1))).trans
  dsimp only [g]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hD),neg_div_neg_eq,←mul_div_assoc,←Real.exp_add]
  apply le_of_eq
  congr 2
  ring


end Borcea
