import Borcea.FiniteCells

namespace Borcea.LowDegreeCover

/-- Coefficients of an ordinary-root support inequality, in the coordinates
of the marked box. The quotient of num and den is the moment exponent. -/
structure OrdinaryBound where
  mark : FiniteCells.Interval
  C : ℚ
  c : ℚ
  k : ℚ
  L : ℚ
  ell : ℚ
  num : ℕ
  den : ℕ
  deriving DecidableEq

end Borcea.LowDegreeCover
