import Borcea.EndpointExteriorOneCircle

namespace Borcea

/-- Absolute coefficient mass of a weighted shifted row in the one-circle test. -/
def archiveAngularRowMass (p : ℕ) (c : ℕ → ℝ) (X : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (p+1), X^k*((j+k).choose k:ℝ)*c j

/-- The archive truncates its angular polynomials after finitely many shifts.
The consecutive binomial ratios bound every later shift, uniformly in the degree. -/
theorem archive_angular_tail (p L : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0≤c j) {X ρ : ℝ}
    (hx : 0≤X) (hρ : X≤ρ) (h1 : ρ<1)
    (hr : X*((p:ℝ)+L+1) ≤ ρ*((L:ℝ)+1)) (count : ℕ) :
    ∑ k ∈ Finset.range count, archiveAngularRowMass p c X (L+k) ≤
      archiveAngularRowMass p c X L/(1-ρ) := by
  let M := archiveAngularRowMass p c X
  have hnonneg (k : ℕ) : 0≤M k := Finset.sum_nonneg (fun j _ => by positivity [hc j])
  have hnext (k : ℕ) (hk : L≤k) : M (k+1) ≤ ρ*M k := by
    dsimp only [M,archiveAngularRowMass]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hnp : (j:ℝ)≤p := by exact_mod_cast (show j≤p by simpa using hj)
    have hk' : (L:ℝ)≤k := by exact_mod_cast hk
    have hbox : X*((j:ℝ)+k+1) ≤ ρ*((k:ℝ)+1) := by
      nlinarith only [hr,mul_le_mul_of_nonneg_left hnp hx,
        mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hk')]
    have he : ((j:ℝ)+k+1)*((j+k).choose k:ℝ) = ((j+(k+1)).choose (k+1):ℝ)*((k:ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (j+k) k
    have hterm : X*((j+(k+1)).choose (k+1):ℝ) ≤ ρ*((j+k).choose k:ℝ) := by
      apply (mul_le_mul_iff_left₀ (show 0<(k:ℝ)+1 by positivity)).mp
      nlinarith only [mul_le_mul_of_nonneg_right hbox (Nat.cast_nonneg (α:=ℝ) ((j+k).choose k)),
        congrArg (fun t : ℝ => X*t) he]
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hterm (mul_nonneg (pow_nonneg hx k) (hc j))]
  have htel (t : ℕ) : (1-ρ)*(∑ k ∈ Finset.range t,M (L+k)) ≤ M L-M (L+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ,Nat.add_succ]
      nlinarith only [ih,hnext (L+t) (by omega)]
  change _ ≤ M L/(1-ρ)
  apply (le_div_iff₀ (sub_pos.mpr h1)).mpr
  linarith only [htel count,hnonneg (L+count)]

end Borcea
