import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Non-normalized dyadics for kernel evaluation of the quartic certificate.
The checker compares integers at a common binary exponent, so none of its
arithmetic operations requires rational normalization. -/
namespace Borcea.QuarticEndpoint

structure D where
  num : ℤ
  exp : ℕ
  deriving Inhabited, DecidableEq, Repr

namespace D

def val (x : D) : ℚ := x.num / 2^x.exp
def ofInt (i : ℤ) : D := ⟨i,0⟩
def neg (x : D) : D := ⟨-x.num,x.exp⟩
def half (x : D) : D := ⟨x.num,x.exp+1⟩
def mul (x y : D) : D := ⟨x.num*y.num,x.exp+y.exp⟩
def sq (x : D) : D := ⟨x.num*x.num,x.exp+x.exp⟩

private def align (x : D) (e : ℕ) := x.num <<< (e-x.exp)
def add (x y : D) : D :=
  let e := max x.exp y.exp
  ⟨align x e + align y e,e⟩
def sub (x y : D) : D :=
  let e := max x.exp y.exp
  ⟨align x e - align y e,e⟩
def le (x y : D) : Bool :=
  let e := max x.exp y.exp
  decide (align x e ≤ align y e)
def lt (x y : D) : Bool :=
  let e := max x.exp y.exp
  decide (align x e < align y e)
def min (x y : D) : D := if le x y then x else y
def max (x y : D) : D := if le x y then y else x

@[simp] theorem val_ofInt (i : ℤ) : (ofInt i).val = i := by simp [val,ofInt]
@[simp] theorem val_neg (x : D) : x.neg.val = -x.val := by simp [val,neg,neg_div]
@[simp] theorem val_half (x : D) : x.half.val = x.val/2 := by
  simp [val,half,pow_succ,div_div]
@[simp] theorem val_mul (x y : D) : (x.mul y).val=x.val*y.val := by
  simp [val,mul,pow_add,div_mul_div_comm]
@[simp] theorem val_sq (x : D) : x.sq.val=x.val^2 := by
  simp [sq,val,pow_two,pow_add,div_mul_div_comm]

private theorem align_val (x : D) (e : ℕ) (h : x.exp ≤ e) :
    ((align x e:ℤ):ℚ) = x.val*2^e := by
  calc
    ((align x e:ℤ):ℚ) = (x.num:ℚ)*2^(e-x.exp) := by simp [align,Int.shiftLeft_eq]
    _ = x.val*(2^x.exp*2^(e-x.exp)) := by
      unfold val
      field_simp
    _ = _ := by rw [← pow_add,show x.exp+(e-x.exp)=e by omega]

@[simp] theorem val_add (x y : D) : (x.add y).val=x.val+y.val := by
  let e := Max.max x.exp y.exp
  change ((align x e+align y e:ℤ):ℚ)/2^e=x.val+y.val
  rw [Int.cast_add,align_val x e (le_max_left ..),align_val y e (le_max_right ..)]
  field_simp

@[simp] theorem val_sub (x y : D) : (x.sub y).val=x.val-y.val := by
  let e := Max.max x.exp y.exp
  change ((align x e-align y e:ℤ):ℚ)/2^e=x.val-y.val
  rw [Int.cast_sub,align_val x e (le_max_left ..),align_val y e (le_max_right ..)]
  field_simp

@[simp] theorem le_eq_true (x y : D) : x.le y = true ↔ x.val ≤ y.val := by
  let e := Max.max x.exp y.exp
  change decide (align x e ≤ align y e) = true ↔ _
  rw [decide_eq_true_eq,← Int.cast_le (R:=ℚ),align_val x e (le_max_left ..),
    align_val y e (le_max_right ..)]
  exact mul_le_mul_iff_left₀ (by positivity)

@[simp] theorem lt_eq_true (x y : D) : x.lt y = true ↔ x.val < y.val := by
  let e := Max.max x.exp y.exp
  change decide (align x e < align y e) = true ↔ _
  rw [decide_eq_true_eq,← Int.cast_lt (R:=ℚ),align_val x e (le_max_left ..),
    align_val y e (le_max_right ..)]
  exact mul_lt_mul_iff_left₀ (by positivity)

@[simp] theorem val_min (x y : D) : (x.min y).val=Min.min x.val y.val := by
  unfold D.min
  split <;> rename_i h
  · exact (min_eq_left ((le_eq_true ..).mp h)).symm
  · exact (min_eq_right (le_of_not_ge (fun H => h ((le_eq_true ..).mpr H)))).symm

@[simp] theorem val_max (x y : D) : (x.max y).val=Max.max x.val y.val := by
  unfold D.max
  split <;> rename_i h
  · exact (max_eq_right ((le_eq_true ..).mp h)).symm
  · exact (max_eq_left (le_of_not_ge (fun H => h ((le_eq_true ..).mpr H)))).symm

private def scaledFloor (x : D) : ℕ := ((x.num <<< 88) >>> x.exp).toNat

def sqrtLower (x : D) : D := ⟨Nat.sqrt (scaledFloor x),44⟩
def sqrtUpper (x : D) : D := ⟨(Nat.sqrt (scaledFloor x) : ℤ)+1,44⟩

private theorem scaledFloor_val (x : D) :
    scaledFloor x = ⌊x.val*(2^44:ℚ)^2⌋.toNat := by
  have he : x.val*(2^44:ℚ)^2 = ((x.num <<< 88:ℤ):ℚ)/((2^x.exp:ℕ):ℚ) := by
    simp only [val,Int.shiftLeft_eq,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [he,Rat.floor_intCast_div_natCast]
  simp [scaledFloor,Int.shiftRight_eq_div_pow]

theorem val_sqrtLower (x : D) :
    x.sqrtLower.val=(Nat.sqrt (⌊x.val*(2^44:ℚ)^2⌋.toNat):ℚ)/(2^44 : ℚ) := by
  simp only [val,sqrtLower,Int.cast_natCast,scaledFloor_val]

theorem val_sqrtUpper (x : D) : x.sqrtUpper.val=x.sqrtLower.val+1/(2^44 : ℚ) := by
  simp only [sqrtUpper,sqrtLower,val,Int.cast_add,Int.cast_one,add_div]

end D
end Borcea.QuarticEndpoint
