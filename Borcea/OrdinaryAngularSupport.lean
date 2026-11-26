import Borcea.OrdinaryTraceCoordinates
import Borcea.OrdinaryRays

namespace Borcea.FiniteExclusions.OrdinaryAngular

noncomputable def radialSq (a y v : ℝ) := a^2+y^2-2*a*y*v

noncomputable def score (a y k d ℓ L t v : ℝ) :=
  Real.log y-k*(v/y)-ℓ*((2*v^2-1)/y^2)+d*(a-y*v)-L*(radialSq a y v)^(t/2)

theorem radialSq_nonneg {a y v : ℝ} (ha : 0≤a) (hy : 0≤y) (hv : v≤1) :
    0≤radialSq a y v := by
  unfold radialSq
  nlinarith only [sq_nonneg (a-y),mul_nonneg (mul_nonneg ha hy) (sub_nonneg.mpr hv)]

/-- Between two angular nodes the only concave quadratic in the upper
support is the inverse-square trace. Its exact interpolation error is at
most one half the squared mesh width times ℓ/y². -/
theorem score_between_nodes {a y k d ℓ L t u v b C E : ℝ} (ha : 0≤a)
    (hy : 0<y) (hℓ : 0≤ℓ) (hL : 0≤L) (ht : 0≤t) (ht2 : t≤2)
    (hub : u<b) (huv : u≤v) (hvb : v≤b) (hb : b≤1)
    (h₀ : score a y k d ℓ L t u ≤ C-E) (h₁ : score a y k d ℓ L t b ≤ C-E)
    (hE : ℓ*(b-u)^2/(2*y^2)≤E) : score a y k d ℓ L t v ≤ C := by
  let w := (v-u)/(b-u)
  have hw : 0≤w := div_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hub.le)
  have hw' : w≤1 := (div_le_one (sub_pos.mpr hub)).mpr (sub_le_sub_right hvb u)
  have mix : (1-w)*u+w*b = v := by dsimp [w]; field_simp [(sub_pos.mpr hub).ne']; ring
  have r0 := radialSq_nonneg ha hy.le (hub.le.trans hb)
  have r1 := radialSq_nonneg ha hy.le hb
  have conc := (Real.concaveOn_rpow (by linarith : 0≤t/2) (by linarith : t/2≤1)).2
    (show radialSq a y u ∈ Set.Ici 0 from r0) (show radialSq a y b ∈ Set.Ici 0 from r1)
    (sub_nonneg.mpr hw') hw (by ring : 1-w+w=1)
  simp only [smul_eq_mul] at conc
  have radmix : (1-w)*radialSq a y u+w*radialSq a y b=radialSq a y v := by
    unfold radialSq
    linear_combination -2*a*y*mix
  rw [radmix] at conc
  have err : (1-w)*u^2+w*b^2-v^2 ≤ (b-u)^2/4 := by
    rw [← mix]
    nlinarith only [sq_nonneg ((b-u)*(w-1/2))]
  have err' := mul_le_mul_of_nonneg_left err (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hℓ) (sq_nonneg y))
  have sl := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hw')
  have sh := mul_le_mul_of_nonneg_left h₁ hw
  dsimp only [score] at sl sh ⊢
  have lin := congrArg (fun x : ℝ => -(k/y+d*y)*x) mix
  rw [show ℓ*(b-u)^2/(2*y^2)=(2*ℓ/y^2)*((b-u)^2/4) by ring] at hE
  have err'' := err'.trans hE
  simp only [div_eq_mul_inv] at sl sh lin err'' conc ⊢
  linarith only [sl,sh,lin,mul_le_mul_of_nonneg_left conc hL,err'']

/-- A rational linear functional of (a,y) supports the Euclidean distance
at a fixed angular node. The certificate involves squared rational inequalities. -/
theorem radial_projection {a y v α γ : ℝ} (hv : v^2≤1) (hα : α^2≤1)
    (hγ : γ^2≤(1-α^2)*(1-v^2)) :
    α*(a-y*v)+γ*y ≤ Real.sqrt (radialSq a y v) := by
  let b := a-y*v
  have id : radialSq a y v=b^2+y^2*(1-v^2) := by dsimp [radialSq,b]; ring
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,id,Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv)))]
  change (α*b+γ*y)^2 ≤ b^2+y^2*(1-v^2)
  by_cases hz : α^2=1
  · have h0 : γ=0 := by nlinarith only [hγ,hz,sq_nonneg γ]
    rw [h0,zero_mul,add_zero,mul_pow,hz,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv))
  · have ha : 0<1-α^2 := sub_pos.mpr (lt_of_le_of_ne hα hz)
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [sq_nonneg ((1-α^2)*b-α*γ*y),
      mul_le_mul_of_nonneg_right hγ (sq_nonneg y)]

end Borcea.FiniteExclusions.OrdinaryAngular
