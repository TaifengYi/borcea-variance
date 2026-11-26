import Borcea.CentroidPanelFixedScore

/-! The mesh endpoints require only subtraction, multiplication and division
by a natural number. Their fractions may stay unreduced until rounding. -/
namespace Borcea.FiniteExclusions.Panel.Fixed

open LowDegreeCover.ProjectedQuadrature BorceaVariance.Certificate

structure Fraction where
  num : ℤ
  den : ℕ
  den_pos : 0 < den

namespace Fraction

def value (x : Fraction) : ℚ := x.num/x.den
def numOf (n : ℕ) : Fraction := ⟨n,1,by decide⟩
def fromRat (q : ℚ) : Fraction := ⟨q.num,q.den,q.den_pos⟩
def sub (x y : Fraction) : Fraction :=
  ⟨x.num*y.den-y.num*x.den,x.den*y.den,Nat.mul_pos x.den_pos y.den_pos⟩
def mul (x y : Fraction) : Fraction := ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.den_pos y.den_pos⟩
def divNat (x : Fraction) (n : ℕ) : Fraction :=
  if hn : 0<n then ⟨x.num,x.den*n,Nat.mul_pos x.den_pos hn⟩ else numOf 0
def positivePart (x : Fraction) : Fraction := ⟨max 0 x.num,x.den,x.den_pos⟩

@[simp] theorem numOf_value (n : ℕ) : (numOf n).value=n := by simp [value,numOf]
@[simp] theorem fromRat_value (q : ℚ) : (fromRat q).value=q := Rat.num_div_den q
@[simp] theorem sub_value (x y : Fraction) : (x.sub y).value=x.value-y.value := by
  have hx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_pos.ne'
  have hy : (y.den:ℚ)≠0 := by exact_mod_cast y.den_pos.ne'
  unfold sub value
  push_cast
  field_simp

@[simp] theorem mul_value (x y : Fraction) : (x.mul y).value=x.value*y.value := by
  simp [mul,value,div_mul_div_comm]

@[simp] theorem divNat_value (x : Fraction) (n : ℕ) : (x.divNat n).value=x.value/n := by
  by_cases hn : 0<n
  · simp [divNat,hn,value,div_div]
  · have : n=0 := by omega
    subst n
    simp [divNat]

@[simp] theorem positivePart_value (x : Fraction) : x.positivePart.value=max 0 x.value := by
  have hd : (0:ℚ)≤x.den := by positivity
  by_cases h : 0≤x.num
  · simp [value,positivePart,max_eq_right h,max_eq_right (div_nonneg (by exact_mod_cast h : (0:ℚ)≤x.num) hd)]
  · have hn := le_of_not_ge h
    simp [value,positivePart,max_eq_left hn,max_eq_left (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn : (x.num:ℚ)≤0) hd)]

def upperNum (S : ℕ) (x : Fraction) : ℕ := x.num.toNat*S/x.den+1

theorem up_le (S : ℕ) (x : Fraction) : up S x.value ≤ x.upperNum S := by
  have hd : (0:ℚ)<x.den := by exact_mod_cast x.den_pos
  have ht : (x.num:ℚ)≤(x.num.toNat:ℚ) := by exact_mod_cast (show x.num≤(x.num.toNat:ℤ) by omega)
  have hi : x.num.toNat*S ≤ (x.upperNum S)*x.den := by
    simpa only [upperNum,Nat.add_mul,one_mul] using (Nat.lt_div_mul_add (a:=x.num.toNat*S) x.den_pos).le
  apply Nat.ceil_le.mpr
  calc
    x.value*S = (x.num:ℚ)*S/x.den := by unfold value; ring
    _ ≤ (x.num.toNat:ℚ)*S/x.den := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hd.le
    _ ≤ _ := (div_le_iff₀ hd).mpr (by exact_mod_cast hi)

end Fraction

private theorem mulUp_mono (S : ℕ) {a b c d : ℕ} (h : a≤b) (g : c≤d) :
    mulUp S a c ≤ mulUp S b d := Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul h g))

theorem powNum_mono (S : ℕ) {a b : ℕ} (h : a≤b) (fuel n : ℕ) : powNum S a fuel n≤powNum S b fuel n := by
  induction fuel generalizing n with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases hn : n=0
    · simp [powNum,hn]
    have hs := mulUp_mono S (ih (n/2)) (ih (n/2))
    by_cases he : n%2=0
    · simpa only [powNum,hn,ite_false,he,ite_true] using hs
    · simpa only [powNum,hn,ite_false,he] using mulUp_mono S hs h

def Profile.fromUpper (f : Profile) (a n : ℕ) : ℕ :=
  match f with
  | .beta | .retainedBeta =>
    let p := powNum precision a (n/2) (n/2)
    if n%2=0 then p else mulUp precision p ((a*precision).sqrt+1)
  | _ => powNum precision a n n

theorem Profile.fromUpper_bound (f : Profile) (x : ℚ) (a n : ℕ) (h : up precision x ≤ a) :
    f.powerNum x n ≤ f.fromUpper a n := by
  have hwhole := powNum_mono precision h n n
  have hp := powNum_mono precision h (n/2) (n/2)
  have hs := Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right precision h))
  cases f with
  | linear | retainedLinear => exact hwhole
  | beta | retainedBeta =>
    by_cases even : n%2=0
    · simpa only [Profile.powerNum,halfNum,Profile.fromUpper,even,ite_true] using hp
    · simpa only [Profile.powerNum,halfNum,Profile.fromUpper,even,ite_false] using mulUp_mono precision hp hs

def Profile.fractionBase (f : Profile) (m : ℕ) (H A K ah u t : Fraction) : Fraction :=
  let one := Fraction.numOf 1
  let q := (one.sub (H.mul t)).sub ((A.mul t).mul (one.sub t))
  let l := one.sub ((one.sub K).mul t)
  let d := (one.sub (ah.mul u)).positivePart
  let retained := fun (x delta : Fraction) => ((((Fraction.numOf m).mul x).sub delta).divNat (m-1)).positivePart
  match f with
  | .beta => q
  | .linear => l
  | .retainedBeta => retained q (d.mul d)
  | .retainedLinear => retained l d

theorem Profile.fractionBase_eq (f : Profile) (m : ℕ) (H A K ah u t : Fraction) :
    (f.fractionBase m H A K ah u t).value = f.base m H.value A.value K.value ah.value u.value t.value := by
  cases f <;> simp [Profile.fractionBase,Profile.base,quadraticValue,linearValue,retainedBaseRat,pow_two]

def fastSegment (f : Profile) (m N j : ℕ) (s H A K ah : ℚ) : ℕ :=
  let l := (Fraction.numOf j).divNat N
  let u := (Fraction.numOf (j+1)).divNat N
  let z := fun t => f.fromUpper ((f.fractionBase m (.fromRat H) (.fromRat A)
    (.fromRat K) (.fromRat ah) u t).upperNum precision) (m-1)
  numerator j (f.weightNum m s) (z l) (z u)

theorem fastSegment_bound (f : Profile) (m N j : ℕ) (s H A K ah : ℚ) :
    segmentNum f m N j s H A K ah ≤ fastSegment f m N j s H A K ah := by
  let u := (Fraction.numOf (j+1)).divNat N
  have h (t : Fraction) : f.powerNum (f.base m H A K ah (grid N (j+1)) t.value) (m-1) ≤
      f.fromUpper ((f.fractionBase m (.fromRat H) (.fromRat A) (.fromRat K) (.fromRat ah) u t).upperNum precision) (m-1) := by
    apply f.fromUpper_bound
    simpa [f.fractionBase_eq,u,grid] using (f.fractionBase m (.fromRat H) (.fromRat A) (.fromRat K) (.fromRat ah) u t).up_le precision
  unfold segmentNum fastSegment numerator
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add <;> apply Nat.mul_le_mul_left
  · simpa only [Fraction.divNat_value,Fraction.numOf_value,grid] using h ((Fraction.numOf j).divNat N)
  · simpa only [u,Fraction.divNat_value,Fraction.numOf_value,grid] using h u

def fastScore (m N bits : ℕ) (b : Box) (M H K : ℚ) : ℚ :=
  let f := fun j => pick ((bits >>> (2*j))%4)
  let total := sumNum (fun j => fastSegment (f j) m N j b.sh H b.betaAA K b.ah) N
  K^m + ((m:ℚ)/(m+1))*M*b.rh*(upperRoot b.sh)^m + b.ah^2*val (denominator N) total

theorem score_le_fastScore (m N bits : ℕ) (b : Box) (M H K : ℚ) :
    score m N bits b M H K ≤ fastScore m N bits b M H K := by
  unfold score fastScore
  dsimp only
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show _≤_ by
    rw [sumNum_eq,sumNum_eq]
    exact Finset.sum_le_sum (fun j _ => fastSegment_bound _ m N j _ _ _ _ _))

end Borcea.FiniteExclusions.Panel.Fixed
