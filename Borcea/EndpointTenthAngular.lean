import Borcea.EndpointTenthAngularProduct
import Borcea.EndpointTenthAngularIntegral
import Borcea.EndpointAngularTruncation
import Borcea.EndpointSmallMedianCentroid

namespace Borcea
open BorceaVariance Set MeasureTheory

/-- Uniform angular exclusion on the disk of radius one tenth when its
scaled mass reaches one thousand. -/
theorem EndpointViolation.tenth_high_angular_of_mass_or {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ))
    (hX : 1000≤(m:ℝ)*a^2) (hor : 10^6≤m ∨ 4000≤(m:ℝ)*a^2) : False := by
  let q := reciprocalFamily a ζ
  let X := (m:ℝ)*a^2
  let H := 1-40/X
  let f (t : ℝ) := ‖originProduct q a t‖
  change 1000≤X at hX
  have hx : 0<X := by linarith
  have hp := v.radius_pos
  have H0 : 0≤H := by dsimp [H]; have := (div_le_one hx).mpr (show 40≤X by linarith); linarith
  have H1 : H≤1 := sub_le_self _ (by positivity)
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  obtain ⟨he,hl⟩ := v.tenth_angular_envelopes (by omega) ha ζ hζ hI
  have he6 : Real.exp (-(15/100*40:ℝ)) ≤ 1/375 := by
    rw [Real.exp_neg,inv_eq_one_div,one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) (show (27/10:ℝ)≤Real.exp 1 by linarith [Real.exp_one_gt_d9]) 6
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh ⊢; linarith
  obtain ⟨hint,hend⟩ := endpoint_tenth_angular_integral_at (D:=40) hX (by norm_num) (by norm_num)
    he6 hf.continuousOn he (fun t ht => hl t ⟨ht.1,ht.2.trans H1⟩)
  change X/(9/10)*(∫ t in (0:ℝ)..H,t*f t) ≤ 69/100 at hint
  change f H≤1/375 at hend
  have hraw := v.angular_fraction_test_cap (by omega) ha (by norm_num) ζ hζ H0 H1
  norm_num only [show (1:ℝ)-1/10=9/10 by norm_num] at hraw
  change 1≤f H+‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))+
    X/(9/10)*(∫ t in (0:ℝ)..H,t*f t) at hraw
  have hscale : (m:ℝ)*(a*(1-H))^2=1600/X := by
    dsimp only [H]; rw [sub_sub_cancel,mul_pow,div_pow,←mul_assoc]
    change X*(40^2/X^2)=_; field_simp; ring
  rw [hscale] at hraw
  have hμ := v.median_small_reciprocal (by omega) ha ζ hζ
  change ‖mean q‖ ≤ 9*a at hμ
  have hμa : ‖mean q‖*a ≤ 9*a^2 := by nlinarith only [mul_le_mul_of_nonneg_right hμ hp.le]
  have cost : ‖mean q‖*a*Real.exp (1+1600/X/2) ≤ 3/10 := by
    by_cases hi : 4000 ≤ X
    · have hd := (div_le_iff₀ hx).mpr (by linarith only [hi] : (1600:ℝ)≤(2/5)*X)
      have hE : Real.exp (1+1600/X/2) ≤ 10/3 := by
        apply le_of_pow_le_pow_left₀ (by decide : 5≠0) (by norm_num)
        rw [←Real.exp_nat_mul]
        have h := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith [Real.exp_one_lt_d9]) 6
        rw [←Real.exp_nat_mul] at h
        apply (Real.exp_le_exp.mpr (show (5:ℕ)*(1+1600/X/2)≤(6:ℕ)*1 by norm_num; linarith)).trans (h.trans _)
        norm_num
      have hA : ‖mean q‖*a ≤ 9/100 := by nlinarith only [hμa,pow_le_pow_left₀ hp.le ha 2]
      nlinarith only [mul_le_mul hA hE (Real.exp_pos _).le (by norm_num)]
    · have hmR : (10:ℝ)^6 ≤ m := by exact_mod_cast hor.resolve_right hi
      have hd := (div_le_iff₀ hx).mpr (by linarith only [hX] : (1600:ℝ)≤(8/5)*X)
      have hE : Real.exp (1+1600/X/2) ≤ (11/4)^2 := by
        have h := Real.exp_le_exp.mpr (show 1+1600/X/2 ≤ (2:ℕ)*1 by linarith)
        rw [Real.exp_nat_mul] at h
        exact h.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤11/4 by linarith [Real.exp_one_lt_d9]) 2)
      have hA : ‖mean q‖*a ≤ 36/1000 := by
        dsimp only [X] at hi
        nlinarith only [le_of_not_ge hi,hμa,mul_le_mul_of_nonneg_right hmR (sq_nonneg a)]
      nlinarith only [mul_le_mul hA hE (Real.exp_pos _).le (by norm_num)]
  nlinarith only [hraw,hint,hend,cost]

theorem EndpointViolation.tenth_high_angular_of_mass {m : ℕ} (hm : 10^6 ≤ m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ))
    (hX : 1000≤(m:ℝ)*a^2) : False :=
  v.tenth_high_angular_of_mass_or (by omega) ha ζ hζ hI hX (Or.inl hm)

/-- On the annulus from one hundredth to one tenth the angular exclusion
applies from ten million unmarked critical points. -/
theorem EndpointViolation.tenth_high_angular_excluded {m : ℕ} (hm : 10^7 ≤ m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hal : 1/100≤a) (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) : False := by
  have hmR : (10:ℝ)^7 ≤ m := by exact_mod_cast hm
  have hs := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) hal 2) (by positivity) (Nat.cast_nonneg m)
  apply v.tenth_high_angular_of_mass (by omega) ha ζ hζ hI
  linarith only [hs]

end Borcea


