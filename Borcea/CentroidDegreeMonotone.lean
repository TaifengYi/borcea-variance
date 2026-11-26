import Borcea.CentroidUniformPrimitive

namespace Borcea.FiniteExclusions
open BorceaVariance

/-- The cubic truncation of the negative binomial series, including its
constant term. Multiplication by 1-g cancels the first three differences. -/
private theorem cubic_reciprocal (m : ℕ) {g : ℝ} (hg : 0≤g) (hg1 : g≤1) :
    (1-g)^m*(1+(m:ℝ)*g+(m:ℝ)*((m:ℝ)+1)/2*g^2+
      (m:ℝ)*((m:ℝ)+1)*((m:ℝ)+2)/6*g^3) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have hn : 0 ≤ (1-g)^m*(((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3))/6*g^4 := by
      have : 0≤1-g := sub_nonneg.mpr hg1
      positivity
    nlinarith only [ih,hn]

noncomputable def unitScore (m : ℕ) (A g : ℝ) :=
  (1-g)^m + A^2*(1-(1+(m:ℝ)*g)*(1-g)^m)/(((m:ℝ)+1)*g^2)

/-- For a fixed factor gap g the exact endpoint plus primitive remainder
is decreasing once (3-mg)A² ≤ 6g. This applies along an unbounded degree
half-line, including the delicate transition mg≈1. -/
theorem unitScore_step (m : ℕ) (A g : ℝ) (hg : 0<g) (hg1 : g≤1)
    (hc : (3-(m:ℝ)*g)*A^2 ≤ 6*g) :
    unitScore (m+1) A g ≤ unitScore m A g := by
  let x : ℝ := m
  let E := (1-g)^m
  let P := 1+x*g+x*(x+1)/2*g^2+x*(x+1)*(x+2)/6*g^3
  have ep : 0 ≤ E := pow_nonneg (sub_nonneg.mpr hg1) _
  have xp : 0 ≤ x := Nat.cast_nonneg _
  have hE : E*P ≤ 1 := cubic_reciprocal m hg.le hg1
  have aux := mul_nonneg (show 0 ≤ 6*g-(3-x*g)*A^2 by linarith only [hc])
    (show 0 ≤ E*(x+1)*(x+2)*g^2/6 by positivity)
  have hbase := mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hE)
  have hD : 0 < (x+1)*(x+2)*g^2 := by positivity
  apply (mul_le_mul_iff_left₀ hD).mp
  dsimp only [unitScore]
  rw [pow_succ]
  push_cast
  change (_ + _/((x+1+1)*g^2))*_ ≤ (_+_/((x+1)*g^2))*_
  rw [show x+1+1=x+2 by ring]
  have h1 : x+1 ≠ 0 := by positivity
  have h2 : x+2 ≠ 0 := by positivity
  field_simp [h1,h2,hg.ne']
  dsimp only [P] at hbase
  dsimp only [E,x] at *
  nlinarith only [hbase,aux]

theorem unitScore_mono {L m : ℕ} (hLm : L≤m) (A g : ℝ) (hg : 0<g) (hg1 : g≤1)
    (hc : (3-(L:ℝ)*g)*A^2 ≤ 6*g) :
    unitScore m A g ≤ unitScore L A g := by
  induction m, hLm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    apply (unitScore_step m A g hg hg1 _).trans ih
    have hm' : (L:ℝ) ≤ m := by exact_mod_cast hm
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hm' hg.le) _) (sq_nonneg _)).trans hc

end Borcea.FiniteExclusions
