import Borcea.EndpointTenthMidChecks
import Borcea.EndpointTenthMidSound
import Borcea.EndpointTenthMidProduct
import Borcea.EndpointTenthAngular

namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem tenth_mid_cell {X : ℝ} (hl : 100≤X) (hu : X<1000) :
    ∃ b : ℕ, b<65 ∧ (TenthMid.lower b:ℝ)≤X ∧ X≤(TenthMid.upper b:ℝ) := by
  let j := ⌊X⌋₊
  have hj0 : 100≤j := Nat.le_floor (by norm_num; linarith)
  have hj : (j:ℝ)≤X := Nat.floor_le (by linarith)
  have hJ : X < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj1 : j<1000 := by exact_mod_cast (show (j:ℝ)<1000 by linarith)
  obtain ⟨b,hb,hlo,hup⟩ : ∃ b : ℕ, b<65 ∧ TenthMid.lowerNat b≤j ∧ j+1≤TenthMid.lowerNat b+TenthMid.width b := by
    by_cases a : j<200
    · let b := (j-100)/5
      have hb : b<20 := by dsimp [b]; omega
      refine ⟨b,by omega,?_,?_⟩ <;> simp only [TenthMid.lowerNat,TenthMid.width,ite_eq_left hb] <;> dsimp [b] <;> omega
    by_cases c : j<400
    · let b := 20+(j-200)/10
      have hb : ¬b<20 := by dsimp [b]; omega
      have hB : b<40 := by dsimp [b]; omega
      refine ⟨b,by omega,?_,?_⟩ <;> simp only [TenthMid.lowerNat,TenthMid.width,ite_eq_right hb,ite_eq_left hB] <;> dsimp [b] <;> omega
    by_cases d : j<800
    · let b := 40+(j-400)/20
      have hb : ¬b<20 := by dsimp [b]; omega
      have hB : ¬b<40 := by dsimp [b]; omega
      have h60 : b<60 := by dsimp [b]; omega
      refine ⟨b,by omega,?_,?_⟩ <;> simp only [TenthMid.lowerNat,TenthMid.width,ite_eq_right hb,ite_eq_right hB,ite_eq_left h60] <;> dsimp [b] <;> omega
    · let b := 60+(j-800)/40
      have hb : ¬b<20 := by dsimp [b]; omega
      have hB : ¬b<40 := by dsimp [b]; omega
      have h60 : ¬b<60 := by dsimp [b]; omega
      refine ⟨b,by dsimp [b]; omega,?_,?_⟩ <;> simp only [TenthMid.lowerNat,TenthMid.width,ite_eq_right hb,ite_eq_right hB,ite_eq_right h60] <;> dsimp [b] <;> omega
  refine ⟨b,hb,?_,?_⟩
  · apply le_trans _ hj
    simp only [TenthMid.lower,Rat.cast_natCast]; exact_mod_cast hlo
  · apply hJ.le.trans
    simp only [TenthMid.upper,TenthMid.lower,Rat.cast_natCast,Rat.cast_add]; exact_mod_cast hup

theorem EndpointViolation.tenth_high_angular_from_million {m : ℕ} (hm : 10^6 ≤ m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hal : 1/100≤a) (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) : False := by
  let X := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  let f (t : ℝ) := ‖originProduct q a t‖
  by_cases hmax : 1000≤X
  · exact v.tenth_high_angular_of_mass hm ha ζ hζ hI hmax
  have hmR : (10:ℝ)^6 ≤ m := by exact_mod_cast hm
  have hmin : 100≤X := by
    dsimp only [X]
    have hh := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) hal 2)
      (by positivity) (Nat.cast_nonneg m)
    linarith only [hh]
  obtain ⟨b,hb,hlo,hhi⟩ := tenth_mid_cell hmin (lt_of_not_ge hmax)
  have hsize : (10:ℝ)^6*a^2 ≤ X := mul_le_mul_of_nonneg_right hmR (sq_nonneg a)
  have hcap : a ≤ 32/1000 := by
    by_contra! hc
    have h := pow_lt_pow_left₀ hc (by norm_num : (0:ℝ)≤32/1000) (by decide : (2:ℕ)≠0)
    linarith only [hsize,le_of_not_ge hmax,h]
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  obtain ⟨he,hl⟩ := v.tenth_mid_angular_envelopes (by omega) hcap ζ hζ hI
  obtain ⟨H,⟨h0,h1⟩,hg⟩ := TenthMid.angular_grid_sound hf (fun t=>norm_nonneg _) he hl
    hlo hhi (TenthMid.good_of_index hb)
  have hr := v.angular_fraction_test_cap (by omega) hcap (by norm_num) ζ hζ h0 h1
  rw [show (1:ℝ)-32/1000=968/1000 by norm_num] at hr
  change 1 ≤ f H+‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))+
    X/(968/1000)*(∫ t in (0:ℝ)..H, t*f t) at hr
  rw [show (m:ℝ)*(a*(1-H))^2=X*(1-H)^2 by dsimp [X]; ring,Real.exp_add] at hr
  have hmu := v.median_small_reciprocal (by omega) ha ζ hζ
  change ‖mean q‖ ≤ 9*a at hmu
  have hma : ‖mean q‖*a ≤ 9*a^2 := by nlinarith only [mul_le_mul_of_nonneg_right hmu v.radius_pos.le]
  have hcost : ‖mean q‖*a*Real.exp 1 ≤ (TenthMid.fee b:ℝ) := by
    simp only [TenthMid.fee,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    nlinarith only [mul_le_mul hma Real.exp_one_lt_d9.le (Real.exp_pos _).le (by positivity),hsize,hhi,sq_nonneg a]
  nlinarith only [hr,hg,mul_le_mul_of_nonneg_right hcost (Real.exp_pos (X*(1-H)^2/2)).le]

end Borcea
