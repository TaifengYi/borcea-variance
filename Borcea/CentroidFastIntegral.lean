import Borcea.ExactQuadrature

namespace Borcea.FiniteExclusions

/-- Integer recurrence for the unweighted quadratic integral. Its common
denominator is carried through the recurrence before the final division. -/
def quadraticAccumulator (u v d : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | k+1 =>
    let (p,q) := quadraticAccumulator u v d k
    (((2*u+v)*(d+v+u)^(k+1)-v*d^(k+1))*q
      -(k+1:ℕ)*(v^2-4*u*d)*p, q*(2*u)*(2*(k+1:ℕ)+1))

private theorem accumulator_ne (u v d : ℤ) (hu : u≠0) (k : ℕ) :
    (quadraticAccumulator u v d k).2≠0 := by
  induction k with
  | zero => simp [quadraticAccumulator]
  | succ k ih =>
    dsimp only [quadraticAccumulator]
    exact mul_ne_zero (mul_ne_zero ih (mul_ne_zero (by decide) hu)) (by omega)

theorem accumulator_exact (u v d : ℤ) (hu : u≠0) (hd : d≠0) (k : ℕ) :
    quadraticIntegral ((u:ℚ)/d) ((v:ℚ)/d) k =
      ((quadraticAccumulator u v d k).1:ℚ)/(d^k*(quadraticAccumulator u v d k).2) := by
  have hD : (d:ℚ)≠0 := by exact_mod_cast hd
  have hU : (u:ℚ)≠0 := by exact_mod_cast hu
  induction k with
  | zero => simp [quadraticIntegral,quadraticAccumulator]
  | succ k ih =>
    have hn : (2*((k:ℚ)+1)+1)≠0 := by positivity
    have hQ : ((quadraticAccumulator u v d k).2:ℚ)≠0 := by exact_mod_cast accumulator_ne u v d hu k
    simp only [quadraticIntegral,ih,quadraticAccumulator,Int.cast_sub,Int.cast_add,
      Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,Int.cast_one,Nat.cast_add,Nat.cast_one]
    rw [show 1+(v:ℚ)/d+u/d=((d:ℚ)+v+u)/d by field_simp,div_pow]
    field_simp
    ring

/-- All inputs to the box integral lie on the common denominator 4096. -/
def fastBetaIntegral (u v : ℤ) (k : ℕ) : ℚ :=
  let d : ℤ := 4096
  let A : ℚ := u/d
  let B : ℚ := v/d
  if u=0 then weightedLinearIntegral B k else
    let (p,q) := quadraticAccumulator u v d k
    (((1+B+A)^(k+1)-1)/(k+1:ℕ)-B*((p:ℚ)/(d^k*q)))/(2*A)

theorem fastBetaIntegral_eq (u v : ℤ) (k : ℕ) :
    fastBetaIntegral u v k = weightedBetaIntegral ((u:ℚ)/4096) ((v:ℚ)/4096) k := by
  by_cases hu : u=0
  · subst u
    simp [fastBetaIntegral,weightedBetaIntegral]
  · have hu' : (u:ℚ)/4096≠0 := div_ne_zero (by exact_mod_cast hu) (by norm_num)
    simp only [fastBetaIntegral,weightedBetaIntegral,hu,hu',ite_false,weightedQuadraticIntegral]
    have eqn := accumulator_exact u v 4096 hu (by decide) k
    norm_num only [Int.cast_ofNat] at eqn ⊢
    rw [eqn]

end Borcea.FiniteExclusions
