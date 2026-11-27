import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace Borcea.FockArithmetic

def scale : ℕ := 100000000

def sqUp (x : ℕ) : ℕ := (x*x+(scale-1))/scale

def sqIter : ℕ→ℕ→ℕ
  | 0, x => x
  | n+1, x => sqUp (sqIter n x)

/-- Positive and negative exponential enclosure using ten rounded
fixed-point squares of the reciprocal tangent majorant. -/
def expUp (z : ℚ) : ℚ :=
  (sqIter 10 ⌈(scale:ℚ)/(1-z/1024)⌉₊ : ℚ)/(scale:ℚ)

private theorem sqUp_le (x : ℕ) :
    ((x:ℝ)/(scale:ℝ))^2 ≤ (sqUp x:ℝ)/(scale:ℝ) := by
  have h : x*x≤sqUp x*scale := by unfold sqUp scale; omega
  have h' : (x:ℝ)*(x:ℝ)≤(sqUp x:ℝ)*(scale:ℝ) := by exact_mod_cast h
  have hS : (0:ℝ)<scale := by norm_num [scale]
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hS) hS]
  nlinarith only [mul_le_mul_of_nonneg_right h' hS.le]

private theorem sqIter_le (x k : ℕ) :
    ((x:ℝ)/(scale:ℝ))^(2^k) ≤ (sqIter k x:ℝ)/(scale:ℝ) := by
  induction k with
  | zero => simp [sqIter]
  | succ k ih =>
    rw [pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (sqUp_le _)

theorem expUp_sound (z : ℚ) (hz : z<1024) : Real.exp (z:ℝ) ≤ (expUp z:ℝ) := by
  have hzr : (z:ℝ)<1024 := by exact_mod_cast hz
  have hden : (0:ℝ)<1-(z:ℝ)/1024 := by linarith
  have hS : (0:ℝ)<scale := by norm_num [scale]
  have he : Real.exp ((z:ℝ)/1024) ≤ 1/(1-(z:ℝ)/1024) := by
    rw [le_div_iff₀ hden]
    have hh := Real.add_one_le_exp (-((z:ℝ)/1024))
    rw [Real.exp_neg] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos ((z:ℝ)/1024)).le,
      mul_inv_cancel₀ (Real.exp_pos ((z:ℝ)/1024)).ne']
  let k := ⌈(scale:ℚ)/(1-z/1024)⌉₊
  have hceil := Nat.le_ceil ((scale:ℚ)/(1-z/1024))
  have hceilR : (scale:ℝ)/(1-(z:ℝ)/1024)≤(k:ℝ) := by exact_mod_cast hceil
  have hk : Real.exp ((z:ℝ)/1024)≤(k:ℝ)/(scale:ℝ) := by
    apply he.trans
    rw [le_div_iff₀ hS]
    simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hceilR
  have H := pow_le_pow_left₀ (Real.exp_pos _).le hk (2^10)
  rw [←Real.exp_nat_mul] at H
  norm_num at H
  rw [show (1024:ℝ)*((z:ℝ)/1024)=z by ring] at H
  apply H.trans
  simpa only [expUp,Rat.cast_div,Rat.cast_natCast,k,show (2:ℕ)^10=1024 by decide] using sqIter_le k 10

end Borcea.FockArithmetic


