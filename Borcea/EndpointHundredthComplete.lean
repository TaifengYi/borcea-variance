import Borcea.EndpointHundredthChecks
import Borcea.EndpointHundredthSound
import Borcea.EndpointHundredthAngular
import Borcea.EndpointHundredthLowAngle

namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem hundredth_cell {X : ℝ} (hl : 20≤X) (hu : X<128) :
    ∃ b : ℕ, b<248 ∧ (HundredthMass.lower b:ℝ)≤X ∧ X≤(HundredthMass.upper b:ℝ) := by
  by_cases hm : X<40
  · let b := ⌊8*(X-20)⌋₊
    have hp : 0≤8*(X-20) := by linarith
    have hb : (b:ℝ)≤8*(X-20) := Nat.floor_le hp
    have hB : 8*(X-20)<(b:ℝ)+1 := Nat.lt_floor_add_one _
    have h160 : b<160 := by exact_mod_cast (show (b:ℝ)<160 by linarith)
    refine ⟨b,by omega,?_,?_⟩
    · simp [HundredthMass.lower,h160]; linarith
    · simp [HundredthMass.upper,HundredthMass.lower,h160]; linarith
  · let j := ⌊X-40⌋₊
    have hj : (j:ℝ) ≤ X-40 := Nat.floor_le (by linarith)
    have hJ : X-40 < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hj88 : j<88 := by exact_mod_cast (show (j:ℝ)<88 by linarith)
    refine ⟨160+j,by omega,?_,?_⟩
    · simp [HundredthMass.lower]; linarith
    · simp [HundredthMass.upper,HundredthMass.lower]; linarith

/-- A hypothetical violation in the hundredth-radius disk has scaled
mass above the first finite grid boundary, in every degree from 149. -/
private theorem hundredth_mass_floor {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/100) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    20≤(m:ℝ)*a^2 := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have h7 := v.scalar
  push_cast at h7
  have hma := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.radius_pos.le ha 2) hm0.le
  have hm70 : 70000 ≤ (m:ℝ) := by linarith only [h7,hma]
  have hlog : 11≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith [Real.exp_one_lt_d9]) 11
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh; linarith
  have ht := v.inner_reciprocal_moment hm (by linarith) ζ hζ
  have hs := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ (fun j => by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a^2)
  nlinarith only [ht,hlog,mul_le_mul_of_nonneg_left h1 hm0.le,mul_le_mul_of_nonneg_left hs.le hm0.le]

/-- The complete hundredth-radius endpoint exclusion at every degree from 149. -/
theorem EndpointViolation.hundredth_radius_gt_from149 {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a) :
    1/100 < a := by
  by_contra! ha
  have hcard : (rootPoly z).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at enum
  obtain ⟨ζ,hζ⟩ := enum
  let q := reciprocalFamily a ζ
  let X := (m:ℝ)*a^2
  let f (t : ℝ) := ‖originProduct q a t‖
  have hI := (v.hundredth_angular_moment_gt hm ha ζ hζ).le
  have hXl := hundredth_mass_floor hm v ha ζ hζ
  have hXu := v.hundredth_high_mass_lt_128 hm ha ζ hζ hI
  obtain ⟨b,hb,hlo,hhi⟩ := hundredth_cell hXl hXu
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  obtain ⟨_,he,hl⟩ := v.hundredth_angular_envelopes hm ha ζ hζ hI
  obtain ⟨H,⟨hH0,hH1⟩,hgrid⟩ := HundredthMass.angular_grid_sound hf (fun _=>norm_nonneg _)
    he hl hlo hhi (HundredthMass.good_of_index hb)
  have hr := v.angular_fraction_test_cap hm ha (by norm_num) ζ hζ hH0 hH1
  norm_num only [show (1:ℝ)-1/100=99/100 by norm_num] at hr
  change 1 ≤ f H+‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))+
    X/(99/100)*(∫ t in (0:ℝ)..H, t*f t) at hr
  rw [show (m:ℝ)*(a*(1-H))^2=X*(1-H)^2 by dsimp [X]; ring,Real.exp_add] at hr
  have hmu := v.median_small_reciprocal hm (by linarith) ζ hζ
  change ‖mean q‖ ≤ 9*a at hmu
  have hma : ‖mean q‖*a ≤ 9/10000 := by
    nlinarith only [mul_le_mul_of_nonneg_right hmu v.radius_pos.le,pow_le_pow_left₀ v.radius_pos.le ha 2]
  have hcost : ‖mean q‖*a*Real.exp 1 ≤ 246/100000 := by
    nlinarith only [mul_le_mul hma Real.exp_one_lt_d9.le (Real.exp_pos _).le (by norm_num)]
  nlinarith only [hr,hgrid,mul_le_mul_of_nonneg_right hcost (Real.exp_pos (X*(1-H)^2/2)).le]

end Borcea

