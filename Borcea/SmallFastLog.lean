import Borcea.SupportRational

namespace Borcea.FiniteExclusions.Support

/-- Homogenized numerator of the degree-twelve Taylor bound for exp. -/
def logNumerator (a b : ℤ) : ℤ :=
    5748019200*a^0*b^12 +
    5748019200*a^1*b^11 +
    2874009600*a^2*b^10 +
    958003200*a^3*b^9 +
    239500800*a^4*b^8 +
    47900160*a^5*b^7 +
    7983360*a^6*b^6 +
    1140480*a^7*b^5 +
    142560*a^8*b^4 +
    15840*a^9*b^3 +
    1584*a^10*b^2 +
    144*a^11*b^1 - 13*a^12

def fastExpPart (v : ℚ) : ℚ :=
  let x := v/8
  (logNumerator x.num x.den : ℚ) / (5748019200*(x.den : ℚ)^12)

private theorem exp_form (v : ℚ) (a b : ℤ) (hb : b ≠ 0) (he : v/8 = (a:ℚ)/b) :
    expPart v = (logNumerator a b : ℚ) / (5748019200*(b:ℚ)^12) := by
  have abs12 (y : ℚ) : |y|^12 = y^12 := by
    rw [show 12=2*6 by decide, pow_mul, sq_abs, pow_mul]
  unfold expPart
  simp only [he, abs12]
  norm_num [Finset.sum_range_succ, Nat.factorial, logNumerator]
  have hq : (b:ℚ)≠0 := by exact_mod_cast hb
  field_simp [hq]
  ring

theorem fastExpPart_eq (v : ℚ) : fastExpPart v = expPart v := by
  let x := v/8
  apply (exp_form v x.num x.den ?_ ?_).symm
  · exact_mod_cast x.den_nz
  · simpa only [Int.cast_natCast] using (Rat.num_div_den x).symm

def fastLogUpperOK (y v : ℚ) : Bool :=
  decide (|v/8| ≤ 1 ∧ 0 ≤ fastExpPart v ∧ y ≤ (fastExpPart v)^8)

theorem fastLogUpperOK_eq (y v : ℚ) : fastLogUpperOK y v = logUpperOK y v := by
  simp only [fastLogUpperOK, logUpperOK, fastExpPart_eq]

end Borcea.FiniteExclusions.Support
