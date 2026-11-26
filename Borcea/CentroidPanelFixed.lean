import Borcea.CentroidPanelCover

/-! Directed fixed-point bounds for the four-profile panel checker. A binary
power keeps its intermediate values as natural numerators with a single
denominator, so the proof kernel only needs integer arithmetic at each step. -/
namespace Borcea.FiniteExclusions.Panel.Fixed

open QuadraticTangZhang

def val (S a : ℕ) : ℚ := (a : ℚ) / S
def up (S : ℕ) (x : ℚ) : ℕ := ⌈x*S⌉₊
def mulUp (S a b : ℕ) : ℕ := a*b/S + 1

theorem val_nonneg (S a : ℕ) : 0 ≤ val S a := by unfold val; positivity

theorem le_val_up {S : ℕ} (hS : 0 < S) (x : ℚ) : x ≤ val S (up S x) :=
  le_roundUp hS x

theorem round_mul_le {S a b : ℕ} (hS : 0<S) {x y : ℚ} (hx0 : 0≤x)
    (hx : x≤val S a) (hy : y≤val S b) : roundUp S (x*y) ≤ val S (mulUp S a b) := by
  have pos : (0:ℚ)<S := by exact_mod_cast hS
  have integer : a*b ≤ (a*b/S+1)*S := by
    have h := Nat.lt_div_mul_add (a:=a*b) hS
    simpa [Nat.add_mul] using h.le
  have frac : (a:ℚ)*b / S ≤ (mulUp S a b : ℕ) := by
    apply (div_le_iff₀ pos).mpr
    exact_mod_cast integer
  have hxy : x*y ≤ val S a * val S b :=
    (mul_le_mul_of_nonneg_left hy hx0).trans (mul_le_mul_of_nonneg_right hx (val_nonneg ..))
  have rounded : ⌈x*y*S⌉₊ ≤ mulUp S a b := by
    apply Nat.ceil_le.mpr
    calc
      x*y*S ≤ val S a * val S b * S := mul_le_mul_of_nonneg_right hxy pos.le
      _ = (a:ℚ)*b/S := by unfold val; field_simp
      _ ≤ _ := frac
  exact div_le_div_of_nonneg_right (by exact_mod_cast rounded) pos.le

def powNum (S a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => S
  | fuel+1, n => if n=0 then S else
      let z := powNum S a fuel (n/2)
      let zz := mulUp S z z
      if n%2=0 then zz else mulUp S zz a

private theorem rounded_nonneg (S : ℕ) (x : ℚ) (n : ℕ) : 0 ≤ roundedPowUpper S x n := by
  rw [roundedPowUpper]
  split_ifs <;> first | exact roundUp_nonneg .. | norm_num

theorem powNum_bound {S a : ℕ} (hS : 0<S) (x : ℚ) (hx : x≤val S a)
    (fuel n : ℕ) (hn : n≤fuel) : roundedPowUpper S x n ≤ val S (powNum S a fuel n) := by
  have pos : (0:ℚ)<S := by exact_mod_cast hS
  induction fuel generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    simp [roundedPowUpper,powNum,val,pos.ne']
  | succ k ih =>
    by_cases hz : n=0
    · subst n
      simp [roundedPowUpper,powNum,val,pos.ne']
    have hpow := ih (n/2) (by omega)
    have sq := round_mul_le hS (rounded_nonneg S x (n/2)) hpow hpow
    rw [roundedPowUpper, dite_eq_right hz, powNum, ite_eq_right hz]
    dsimp only
    split
    · exact sq
    · exact round_mul_le hS (roundUp_nonneg ..) sq hx

def whole (S : ℕ) (x : ℚ) (n : ℕ) : ℚ := val S (powNum S (up S x) n n)

def halfNum (S : ℕ) (x : ℚ) (n : ℕ) : ℕ :=
  let a := up S x
  let p := powNum S a (n/2) (n/2)
  if n%2=0 then p else mulUp S p ((a*S).sqrt+1)

def half (S : ℕ) (x : ℚ) (n : ℕ) : ℚ := val S (halfNum S x n)

theorem whole_bound {S : ℕ} (hS : 0<S) (x : ℚ) (n : ℕ) : roundedPowUpper S x n ≤ whole S x n :=
  powNum_bound hS x (le_val_up hS x) n n le_rfl

theorem half_bound {S : ℕ} (hS : 0<S) (x : ℚ) (n : ℕ) : halfPowerUpper S x n ≤ half S x n := by
  have hpow := whole_bound hS x (n/2)
  unfold halfPowerUpper half halfNum
  dsimp only
  by_cases even : n%2=0
  · simpa only [even,ite_true,whole] using hpow
  · simp only [even,ite_false]
    exact round_mul_le hS (rounded_nonneg ..) hpow (le_refl _)

end Borcea.FiniteExclusions.Panel.Fixed
