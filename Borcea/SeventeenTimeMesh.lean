import Borcea.SeventeenFiniteClosurePrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Borcea.FiniteExclusions.SharpLog.Mesh
open BorceaVariance MeasureTheory

def endpoint (j : ℕ) : ℚ := (j:ℚ)/16

def profile (A h x : ℚ) : ℚ := 1-h*x-A*x*(1-x)

def height (L : ℕ) (A h K : ℚ) (j : ℕ) : ℚ :=
  let l := endpoint j
  let u := endpoint (j+1)
  min ((max 0 (max (profile A h l) (profile A h u)))^((L-1)/2))
    ((1-(1-K)*l)^(L-1))

def meshIntegral (L : ℕ) (A h K : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 16, ((endpoint (j+1))^2-(endpoint j)^2)/2*height L A h K j

private theorem profile_max {A h l u x : ℝ} (hA : 0≤A) (hl : l≤x) (hu : x≤u) :
    1-h*x-A*x*(1-x) ≤ max (1-h*l-A*l*(1-l)) (1-h*u-A*u*(1-u)) := by
  let f := fun y : ℝ => 1-h*y-A*y*(1-y)
  by_cases he : l=u
  · rw [show x=l by linarith,← he,max_self]
  have hpos : 0<u-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) he)
  let M := max (f l) (f u)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (f l) (f u)) (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (f l) (f u)) (sub_nonneg.mpr hl)
  change (u-x)*f l ≤ (u-x)*M at h1
  change (x-l)*f u ≤ (x-l)*M at h2
  change f x ≤ M
  apply (mul_le_mul_iff_right₀ hpos).mp
  dsimp only [f] at h1 h2 ⊢
  nlinarith only [h1,h2,mul_nonneg (mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hl))
    (sub_nonneg.mpr hu)) hpos.le]

theorem mesh_remainder {L m H : ℕ} (hL : 2≤L) (hLm : L≤m) (hmH : m≤H)
    (q : Fin m → ℂ) (hunit : ∀j, ‖q j‖≤1) (a : ℝ) {A h K : ℚ}
    (hA0 : 0≤A) (hA : (A:ℝ)≤a^2*secondMoment q) (hh : (h:ℝ)≤2*a*(mean q).re-a^2*secondMoment q)
    (hK : factorMean q a 1≤(K:ℝ)) (hK1 : K≤1) :
    (∫ x in (0:ℝ)..1, x*directMajorant q a x) ≤ (H:ℝ)*(meshIntegral L A h K:ℝ) := by
  let p := fun j : ℕ => (endpoint j:ℝ)
  let f := fun x : ℝ => x*directMajorant q a x
  have cont : Continuous f := by dsimp [f,directMajorant]; fun_prop
  have hm : 0<m := by omega
  have hA0' : 0≤(A:ℝ) := by exact_mod_cast hA0
  have hK1' : (K:ℝ)≤1 := by exact_mod_cast hK1
  have pp (j : ℕ) : 0≤p j := by dsimp [p,endpoint]; positivity
  have pu (j : ℕ) : p j ≤ p (j+1) := by dsimp [p,endpoint]; push_cast; linarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=p) (n:=16)
    (fun j _ => cont.intervalIntegrable (p j) (p (j+1)) (μ:=volume))
  have at0 : p 0=0 := by norm_num [p,endpoint]
  have at1 : p 16=1 := by norm_num [p,endpoint]
  rw [at0,at1] at hsum
  change (∫ x in (0:ℝ)..1, f x) ≤ _
  rw [← hsum]
  unfold meshIntegral
  push_cast only [Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj16 : j<16 := Finset.mem_range.mp hj
  have p1 : p (j+1)≤1 := by
    dsimp [p,endpoint]; push_cast
    have : (j:ℝ)≤15 := by exact_mod_cast (show j≤15 by omega)
    linarith
  let v := (height L A h K j:ℝ)
  have ho (x : ℝ) (hx : x∈Set.Icc (p j) (p (j+1))) : f x ≤ x*((H:ℝ)*v) := by
    let F := factorMean q a x
    have hx0 := (pp j).trans hx.1
    have hx1 := hx.2.trans p1
    have F0 : 0≤F := factorMean_nonneg _ _ _
    have Fl := factorMean_linear_majorant hm q a hK hx0 hx1
    have F1 : F≤1 := Fl.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hK1') hx0))
    have fq := factorMean_sq_le_beta hm q a x
    have quad : F^2≤1-(h:ℝ)*x-(A:ℝ)*x*(1-x) := by
      unfold beta at fq
      change F^2 ≤ _ at fq
      nlinarith only [fq,mul_le_mul_of_nonneg_right hh hx0,
        mul_le_mul_of_nonneg_right hA (mul_nonneg hx0 (sub_nonneg.mpr hx1))]
    have profileUB := quad.trans (profile_max hA0' hx.1 hx.2)
    have hpow := pow_le_pow_left₀ (sq_nonneg F) (profileUB.trans
      (le_max_right 0 _)) ((L-1)/2)
    rw [← pow_mul] at hpow
    have hfirst := (pow_le_pow_of_le_one F0 F1 (show 2*((L-1)/2)≤m-1 by omega)).trans hpow
    have hsecond := (pow_le_pow_of_le_one F0 F1 (show L-1≤m-1 by omega)).trans
      (pow_le_pow_left₀ F0 (Fl.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hK1')) _)) (L-1))
    have hbound : F^(m-1) ≤ v := by
      dsimp only [v,height,profile]
      push_cast
      exact le_min hfirst hsecond
    have direct := (directMajorant_le_first_moment hm q hunit a x).trans
      (mul_le_mul (show (m:ℝ)≤H by exact_mod_cast hmH) hbound (pow_nonneg F0 _) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left direct hx0
  have integ := intervalIntegral.integral_mono_on (μ:=volume) (pu j) (cont.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => x*((H:ℝ)*v))).intervalIntegrable _ _) ho
  rw [intervalIntegral.integral_mul_const,integral_id] at integ
  exact integ.trans_eq (by change _ = (H:ℝ)*(((p (j+1))^2-(p j)^2)/2*v); ring)

end Borcea.FiniteExclusions.SharpLog.Mesh
