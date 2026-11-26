import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Borcea.FiniteExclusions.Support

/-- Signed Taylor lower bound for exp(v/8), evaluated by the kernel over
the rationals. Taking its eighth power certifies the log of each bin endpoint. -/
def expPart (v : ℚ) : ℚ :=
  let x := v/8
  (∑ j∈Finset.range 12, x^j / (j.factorial:ℚ)) -
    |x|^12*(13/(12).factorial/12)

def logUpperOK (y v : ℚ) : Bool :=
  decide (|v/8| ≤ 1 ∧ 0≤expPart v ∧ y ≤ (expPart v)^8)

theorem logUpper_sound {y v : ℚ} (h : logUpperOK y v) {x : ℝ}
    (hx : 0<x) (hy : x≤(y:ℝ)) : Real.log x ≤ (v:ℝ) := by
  obtain ⟨hr,hp,he⟩ := of_decide_eq_true h
  let u : ℝ := (v:ℝ)/8
  have hu : |u|≤1 := by dsimp [u]; exact_mod_cast hr
  have hE := Real.exp_bound hu (by decide : 0<12)
  have hpart : (expPart v:ℝ) ≤ Real.exp u := by
    have hh := (abs_sub_le_iff.mp hE).2
    unfold expPart
    push_cast
    change (∑ j∈Finset.range 12, u^j/(j.factorial:ℝ)) -
      |u|^12*(13/((12).factorial:ℝ)/12) ≤ _
    norm_num only [Nat.succ_eq_add_one,Nat.cast_ofNat,Nat.reduceAdd,Nat.factorial] at hh ⊢
    linarith only [hh]
  apply (Real.log_le_iff_le_exp hx).mpr
  apply hy.trans ((show (y:ℝ)≤(expPart v:ℝ)^8 by exact_mod_cast he).trans _)
  have hp' : (0:ℝ)≤(expPart v:ℝ) := by exact_mod_cast hp
  apply (pow_le_pow_left₀ hp' hpart 8).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  dsimp [u]; ring

/-- A proposed lower bound for a fractional power costs one comparison
between integer powers, including the case of zero radius. -/
theorem power_lower {p d : ℕ} (hd : 0<d) {R u B : ℝ}
    (hR : 0≤R) (hu : 0≤u) (hB : 0≤B) (huB : u≤R^2)
    (h : B^(2*d)≤u^p) : B ≤ R^((p:ℝ)/(d:ℝ)) := by
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  apply (pow_le_pow_iff_left₀ hB (Real.rpow_nonneg hR _) (by omega : 2*d≠0)).mp
  rw [← Real.rpow_mul_natCast hR]
  have eqn : (p:ℝ)/(d:ℝ)*(↑(2*d):ℝ)=(↑(2*p):ℝ) := by push_cast; field_simp
  rw [eqn,Real.rpow_natCast,pow_mul R]
  exact h.trans (pow_le_pow_left₀ hu huB p)

end Borcea.FiniteExclusions.Support
