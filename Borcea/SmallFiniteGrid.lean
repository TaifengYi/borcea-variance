import Borcea.CentroidPanelFixedScore

namespace Borcea.LowDegreeCover.SmallGrid
open BorceaVariance BorceaVariance.Certificate FiniteExclusions Panel.Fixed ProjectedQuadrature

/-! All per-panel arithmetic below uses natural or integer numerators. The
    four coefficients are rounded once per box, directly on the mesh index. -/

structure Coefficients where
  quadraticLinear : ℤ
  quadraticSquare : ℤ
  linear : ℤ
  distance : ℕ
  betaWeight : ℕ
  linearWeight : ℕ
  retainedWeight : ℕ
  deriving Inhabited

def signedVal (a : ℤ) : ℚ := (a:ℚ)/(precision:ℚ)

def Coefficients.valid (g : Coefficients) (m N : ℕ) (s H A K ah : ℚ) : Prop :=
  -(H+A)/(N:ℚ) ≤ signedVal g.quadraticLinear ∧
    A/(N:ℚ)^2 ≤ signedVal g.quadraticSquare ∧ (K-1)/(N:ℚ) ≤ signedVal g.linear ∧
    ah/(N:ℚ) ≤ val precision g.distance ∧
    Profile.beta.weightNum m s ≤ g.betaWeight ∧ Profile.linear.weightNum m s ≤ g.linearWeight ∧
    up precision (m*s) ≤ g.retainedWeight

instance (g : Coefficients) (m N : ℕ) (s H A K ah : ℚ) : Decidable (g.valid m N s H A K ah) := by
  unfold Coefficients.valid
  infer_instance

def coefficients (m N : ℕ) (s H A K ah : ℚ) : Coefficients :=
  ⟨⌈(-(H+A)/(N:ℚ))*(precision:ℚ)⌉,⌈(A/(N:ℚ)^2)*(precision:ℚ)⌉,
    ⌈((K-1)/(N:ℚ))*(precision:ℚ)⌉,up precision (ah/(N:ℚ)),Profile.beta.weightNum m s,
    Profile.linear.weightNum m s,up precision (m*s)⟩

def betaNum (g : Coefficients) (i : ℕ) : ℕ :=
  ((precision:ℤ)+g.quadraticLinear*i+g.quadraticSquare*i*i).toNat

def linearNum (g : Coefficients) (i : ℕ) : ℕ := ((precision:ℤ)+g.linear*i).toNat
def distanceNum (g : Coefficients) (j : ℕ) : ℕ := precision-g.distance*(j+1)

private theorem pos : (0:ℚ)<precision := by decide

private theorem signed_le_nat (x : ℤ) : signedVal x≤val precision x.toNat := by
  apply div_le_div_of_nonneg_right _ pos.le
  exact_mod_cast (show x≤(x.toNat:ℤ) by omega)

theorem beta_upper {g : Coefficients} {m N : ℕ} {s H A K ah : ℚ}
    (h : g.valid m N s H A K ah) (i : ℕ) :
    quadraticValue H A (grid N i) ≤ val precision (betaNum g i) := by
  have hi : (0:ℚ) ≤ (i:ℚ) := by positivity
  calc
    _ = 1 + (-(H+A)/(N:ℚ))*(i:ℚ) + (A/(N:ℚ)^2)*(i:ℚ)*(i:ℚ) := by
      unfold quadraticValue grid
      ring
    _ ≤ 1+signedVal g.quadraticLinear*(i:ℚ)+signedVal g.quadraticSquare*(i:ℚ)*(i:ℚ) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.1 hi))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2.1 hi) hi)
    _ = signedVal ((precision:ℤ)+g.quadraticLinear*i+g.quadraticSquare*i*i) := by
      unfold signedVal
      push_cast
      field_simp [ne_of_gt pos]
    _ ≤ _ := signed_le_nat _

theorem linear_upper {g : Coefficients} {m N : ℕ} {s H A K ah : ℚ}
    (h : g.valid m N s H A K ah) (i : ℕ) :
    linearValue K (grid N i) ≤ val precision (linearNum g i) := by
  calc
    _ = 1 + ((K-1)/(N:ℚ))*(i:ℚ) := by unfold linearValue grid; ring
    _ ≤ 1+signedVal g.linear*(i:ℚ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right h.2.2.1 (Nat.cast_nonneg i))
    _ = signedVal ((precision:ℤ)+g.linear*i) := by
      unfold signedVal
      push_cast
      field_simp [ne_of_gt pos]
    _ ≤ _ := signed_le_nat _

theorem distance_lower {g : Coefficients} {m N : ℕ} {s H A K ah : ℚ}
    (h : g.valid m N s H A K ah) (j : ℕ) :
    val precision (distanceNum g j) ≤ max 0 (1-ah*grid N (j+1)) := by
  unfold distanceNum
  by_cases cut : g.distance*(j+1)≤precision
  · apply le_trans _ (le_max_right ..)
    unfold val
    rw [Nat.cast_sub cut]
    push_cast
    have d := mul_le_mul_of_nonneg_right h.2.2.2.1 (Nat.cast_nonneg (α:=ℚ) (j+1))
    unfold val grid at *
    push_cast at *
    calc
      _ = 1 - (g.distance/(precision:ℚ))*((j:ℚ)+1) := by field_simp [ne_of_gt pos]
      _ ≤ 1-ah*((j+1)/(N:ℚ)) := by
        calc
          _ ≤ 1-(ah/(N:ℚ))*((j:ℚ)+1) := sub_le_sub_left d _
          _ = _ := by ring
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simpa [val] using (le_max_left (0:ℚ) (1-ah*grid N (j+1)))

def quotient (x y d : ℕ) : ℕ := (x-y)/d+1

private theorem quotient_bound (x y d : ℕ) (hd : 0<d) :
    ((x:ℚ)-y)/d ≤ (quotient x y d:ℚ) := by
  have dz : (0:ℚ)<d := by exact_mod_cast hd
  have sub : (x:ℚ)-y≤((x-y:ℕ):ℚ) := by
    by_cases h : y≤x
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have : (x:ℚ)≤y := by exact_mod_cast le_of_not_ge h
      simpa using sub_nonpos.mpr this
  apply (div_le_iff₀ dz).mpr
  apply sub.trans
  have bound := Nat.lt_div_mul_add (a:=x-y) hd
  have : x-y≤quotient x y d*d := by simpa [quotient,Nat.add_mul] using bound.le
  exact_mod_cast this

def retainedBeta (m x d : ℕ) := quotient (m*x*precision) (d*d) ((m-1)*precision)
def retainedLinear (m x d : ℕ) := quotient (m*x) d (m-1)

private theorem retained_mono {m : ℕ} {x y u v : ℚ} (hxy : x≤y) (huv : u≤v) :
    retainedBaseRat m v x ≤ retainedBaseRat m u y := by
  apply max_le_max le_rfl
  exact div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)) huv)
    (Nat.cast_nonneg _)

private theorem retained_beta_bound {m : ℕ} (hm : 2≤m) (x d : ℕ) :
    retainedBaseRat m (val precision d ^ 2) (val precision x) ≤ val precision (retainedBeta m x d) := by
  apply max_le (val_nonneg ..)
  have hd : 0<(m-1)*precision := Nat.mul_pos (by omega) (by decide)
  have h := quotient_bound (m*x*precision) (d*d) ((m-1)*precision) hd
  have hm' : (0:ℚ)<(m-1:ℕ) := by exact_mod_cast (show 0<m-1 by omega)
  unfold retainedBeta val
  apply (le_div_iff₀ pos).mpr
  apply le_trans _ h
  apply le_of_eq
  push_cast
  field_simp [ne_of_gt hm',ne_of_gt pos]

private theorem retained_linear_bound {m : ℕ} (hm : 2≤m) (x d : ℕ) :
    retainedBaseRat m (val precision d) (val precision x) ≤ val precision (retainedLinear m x d) := by
  apply max_le (val_nonneg ..)
  have hd : 0<m-1 := by omega
  have h := quotient_bound (m*x) d (m-1) hd
  have hm' : (0:ℚ)<(m-1:ℕ) := by exact_mod_cast hd
  unfold retainedLinear val
  apply (le_div_iff₀ pos).mpr
  apply le_trans _ h
  apply le_of_eq
  push_cast
  field_simp [ne_of_gt hm',ne_of_gt pos]

def base (f : Profile) (m : ℕ) (g : Coefficients) (j i : ℕ) : ℕ :=
  match f with
  | .beta => betaNum g i
  | .linear => linearNum g i
  | .retainedBeta => retainedBeta m (betaNum g i) (distanceNum g j)
  | .retainedLinear => retainedLinear m (linearNum g i) (distanceNum g j)

theorem base_bound (f : Profile) {g : Coefficients} {m N : ℕ} {s H A K ah : ℚ}
    (hm : 2≤m) (h : g.valid m N s H A K ah) (j i : ℕ) :
    f.base m H A K ah (grid N (j+1)) (grid N i) ≤ val precision (base f m g j i) := by
  cases f with
  | beta => exact beta_upper h i
  | linear => exact linear_upper h i
  | retainedBeta =>
    exact (retained_mono (beta_upper h i) (pow_le_pow_left₀ (val_nonneg ..) (distance_lower h j) 2)).trans
      (retained_beta_bound hm _ _)
  | retainedLinear =>
    exact (retained_mono (linear_upper h i) (distance_lower h j)).trans
      (retained_linear_bound hm _ _)

end Borcea.LowDegreeCover.SmallGrid
