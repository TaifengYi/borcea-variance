import Borcea.SmallFiniteGrid
import Borcea.SmallFiniteFixed

namespace Borcea.LowDegreeCover.SmallGrid
open BorceaVariance FiniteCells FiniteExclusions Panel.Fixed ProjectedQuadrature

private theorem mul_mono {S a b c d : ℕ} (ha : a≤b) (hc : c≤d) :
    mulUp S a c ≤ mulUp S b d :=
  Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul ha hc))

private theorem pow_mono {S a b : ℕ} (h : a≤b) (fuel n : ℕ) :
    powNum S a fuel n ≤ powNum S b fuel n := by
  induction fuel generalizing n with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [powNum,powNum]
    split
    · exact le_rfl
    · dsimp only
      split
      · exact mul_mono (ih _) (ih _)
      · exact mul_mono (mul_mono (ih _) (ih _)) h

def power (f : Profile) (x e : ℕ) : ℕ :=
  match f with
  | .beta | .retainedBeta =>
    let p := powNum precision x (e/2) (e/2)
    if e%2=0 then p else mulUp precision p ((x*precision).sqrt+1)
  | .linear | .retainedLinear => powNum precision x e e

theorem power_bound (f : Profile) {v : ℚ} {x : ℕ} (h : v≤val precision x) (e : ℕ) :
    f.powerNum v e ≤ power f x e := by
  have pos : (0:ℚ)<precision := by decide
  have ceil : up precision v ≤ x := Nat.ceil_le.mpr ((le_div_iff₀ pos).mp h)
  have a := pow_mono (S:=precision) ceil (e/2) (e/2)
  have d := Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right precision ceil))
  cases f <;> try exact pow_mono (S:=precision) ceil e e
  all_goals
    change (if e%2=0 then _ else _) ≤ (if e%2=0 then _ else _)
    split <;> first | exact a | exact mul_mono a d

def weight (f : Profile) (g : Coefficients) : ℕ :=
  match f with
  | .beta => g.betaWeight
  | .linear => g.linearWeight
  | _ => g.retainedWeight

def panel (f : Profile) (g : Coefficients) (m j : ℕ) : ℕ :=
  numerator j (weight f g) (power f (base f m g j j) (m-1)) (power f (base f m g j (j+1)) (m-1))

theorem panel_bound (f : Profile) {g : Coefficients} {m N : ℕ} {s H A K ah : ℚ}
    (hm : 2≤m) (h : g.valid m N s H A K ah) (j : ℕ) :
    segmentNum f m N j s H A K ah ≤ panel f g m j := by
  have w : f.weightNum m s≤weight f g := by
    rcases h with ⟨_,_,_,_,hb,hl,hr⟩
    cases f <;> first | exact hb | exact hl | exact hr
  unfold segmentNum panel numerator
  dsimp only
  exact Nat.mul_le_mul w (Nat.add_le_add
    (Nat.mul_le_mul_left _ (power_bound f (base_bound f hm h _ _) _))
    (Nat.mul_le_mul_left _ (power_bound f (base_bound f hm h _ _) _)))

def integral (g : Coefficients) (m N bits : ℕ) : ℚ :=
  val (denominator N) (sumNum (fun j => panel (pick ((bits >>> (2*j))%4)) g m j) N)

theorem integral_bound {g : Coefficients} {m N bits : ℕ} (hm : 2≤m) (b : Cell) {H K : ℚ}
    (h : g.valid m N b.box.sh H b.box.betaAA K b.box.ah) :
    SmallFixed.integral m N bits b H K ≤ integral g m N bits := by
  unfold SmallFixed.integral integral val
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [sumNum_eq,sumNum_eq]
  exact Finset.sum_le_sum (fun j _ => panel_bound _ hm h j)

def check (g : Coefficients) (m N bits : ℕ) (b : Cell) (H K E : ℚ) : Bool :=
  decide (g.valid m N b.box.sh H b.box.betaAA K b.box.ah ∧
    0<N ∧ 0≤b.box.al ∧ 0≤b.box.sl ∧ 0≤b.box.sh ∧
    min (SmallFixed.regular m b K) E + b.box.ah^2*integral g m N bits < 1)

theorem sound {g : Coefficients} {m N bits : ℕ} (hm : 2≤m) {b : Cell} {H K E : ℚ}
    (ok : check g m N bits b H K E = true) : SmallFixed.check m N bits b H K E = true := by
  obtain ⟨hc,hN,al,sl,sh,bound⟩ := of_decide_eq_true ok
  unfold SmallFixed.check
  apply decide_eq_true
  refine ⟨hN,al,sl,sh,?_⟩
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_bound hm b hc) (sq_nonneg _))) bound

/-- Native choice generator; every mask is admissible to the proof. -/
def bestBits (g : Coefficients) (m N : ℕ) : ℕ := Id.run do
  let mut bits := 0
  for j in [0:N] do
    let a := panel .beta g m j
    let b := panel .linear g m j
    let c := panel .retainedBeta g m j
    let d := panel .retainedLinear g m j
    let lo := min a b
    let hi := min c d
    let pick := if lo≤hi then (if a≤b then 0 else 1) else (if c≤d then 2 else 3)
    bits := bits+(pick <<< (2*j))
  return bits

end Borcea.LowDegreeCover.SmallGrid
