import Borcea.EndpointMediumAngleProduct
import Borcea.EndpointMiddleAdjointSignedCells

namespace Borcea.MediumShape
open BorceaVariance

private theorem product_linear {m : ℕ} (q : Fin m → ℂ) (a t : ℝ) :
    ‖originProduct q a t‖ ≤ Real.exp (-(a*t)*(∑j,(q j).re)+(a*t)^2/2*(∑j,‖q j‖^2)) := by
  let F j := ‖1-(a:ℂ)*(t:ℂ)*q j‖
  let E j := -(a*t)*(q j).re+(a*t)^2/2*‖q j‖^2
  have point j : F j≤Real.exp (E j) := by
    have eq : (F j)^2=1+(a*t)^2*‖q j‖^2-2*a*t*(q j).re := by
      dsimp only [F]
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
        Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im];ring
    have e := Real.add_one_le_exp (E j)
    dsimp only [E] at e ⊢;nlinarith only [e,eq,sq_nonneg (F j-1)]
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun j _=>(norm_nonneg _ : 0≤F j)) (fun j _=>point j)
  rw [←Real.exp_sum] at h
  simpa only [originProduct,QuadraticTangZhang.originProduct,norm_prod,F,E,Finset.sum_add_distrib,←Finset.mul_sum] using h

structure Ray {m : ℕ} (q : Fin m→ℂ) (a W ρ j : ℝ) : Prop where
  radius : 0≤a
  upper : a≤9/4
  unit : ∀i,‖q i‖≤1
  budget : ∑i,‖1-(a:ℂ)*q i‖≤m
  mass : ∑i,‖q i‖^2=W
  drift : ∑i,(q i).re=ρ*a*W
  angle : ∑i,(q i).im^2=j*W
  quadratic : (∑i,q i^2).re=W-2*(j*W)

/-- Physical bounds for a point on the ray, expressed in its dimensionless
radius, real drift and angular second moment. -/
theorem ray_bounds {m : ℕ} {q : Fin m→ℂ} {a W ρ j t c g k : ℝ}
    (h : Ray q a W ρ j) (ht : 0≤t) (ht1 : t≤1) (hc : 0≤c)
    (hc₁ : c*(1+a*t)≤1) (hc₂ : c*t*(1+a)≤1-t)
    (hg : 0≤g) (hg₁ : 2*g*(1+a)*(1+a*t)≤1-t)
    (hk : 0≤k) (hk₁ : k*(1+a*t)≤1) :
    let Y := a^2*W
    let f := ‖originProduct q a t‖
    f≤Real.exp (-(c*t^2*Y/2)) ∧
    directMajorant q a t≤W*(3*Real.exp (-(c*t^2*Y/2))) ∧
    f≤Real.exp (-(Y*t*(ρ-t/2))) ∧
    f≤Real.exp (-(Y*t*((1+k)*g*j+k*(t/2-ρ)))) ∧
    (a*t<1 → f≤Real.exp (-(Y*t*(ρ+t*(1/2-j-a*t/3-(a*t)^2/(4*(1-a*t))))))) := by
  have ha := h.radius
  have A := h.upper
  have a2 : a^2≤2*(1+a) := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr A),A]
  have loss : t+c*t^2*a^2/2≤1 := by
    nlinarith only [mul_le_mul_of_nonneg_left a2 (mul_nonneg hc (sq_nonneg t)),
      mul_le_mul_of_nonneg_left hc₂ ht,mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht1)]
  have hg' := product_shape q h.unit ha ht ht1 hc hc₁ hc₂ h.budget loss
  dsimp only at hg' ⊢
  rw [h.mass] at hg'
  have hprod (x : ℝ) : ‖originProduct q a t‖≤Real.exp x → ∀y:ℝ,x=y → ‖originProduct q a t‖≤Real.exp y := by rintro hh _ rfl;exact hh
  refine ⟨hprod _ hg'.1 _ (by ring),?_,?_,?_,?_⟩
  · convert hg'.2 using 4 <;> ring
  · have hh := product_linear q a t;rw [h.mass,h.drift] at hh
    exact hprod _ hh _ (by ring)
  · have hh := product_angle q h.unit ha ht ht1 hg hk hg₁ hk₁ h.budget
    dsimp only at hh;rw [h.mass,h.drift,h.angle] at hh
    exact hprod _ hh _ (by ring)
  · intro hu
    have he := middle_signed_product_price q h.unit (mul_nonneg ha ht) hu h.mass h.drift
      (C:=1-2*j) (by rw [←Complex.re_sum,h.quadratic];apply le_of_eq;ring)
    simp only [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul] at he ⊢
    apply he.trans (Real.exp_le_exp.mpr (le_of_eq _))
    field_simp [ne_of_gt (sub_pos.mpr hu)]
    ring

end Borcea.MediumShape
