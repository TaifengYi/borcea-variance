import Borcea.FiniteBetaBox
import Borcea.RootLogRegister

namespace Borcea.FiniteExclusions

/-- Physical inequalities used by the three-coordinate finite-exponent checker.
The critical count m lies between L and H. The modulus k is the factor mean,
r is the reciprocal mean modulus, and s is the reciprocal second moment. -/
structure CentroidEnvelopeWithProduct (L H : ℕ) (V logLB P : ℚ) (a r s k : ℝ) : Prop where
  feasible : Feasible a r s V
  factor_nonneg : 0 ≤ k
  factor_power : k^11 ≤ s^4
  factor_gap : a^2*s ≤ (4*a+2)*(1-k)
  factor_beta (b : Box) (hb : b.Contains a r s) (hpos : 0 ≤ b.al ∧ 0 ≤ b.rl ∧ 0 ≤ b.sl) :
    k^2 ≤ 1-(b.betaH V:ℝ)
  log_bound (i : Fin 128) (hai : a ≤ (RootLog.upper i:ℝ)) :
    (logLB:ℝ) ≤ (H:ℝ)*(RootLog.row i).cap+(L:ℝ)*(s-1)/2+3/4
  primitive (K : ℝ) (hk : k ≤ K) (hk1 : K < 1) (M : ℝ) (hM : min (P:ℝ) (2*a) ≤ M) :
    1 ≤ K^L+((H:ℝ)/((H:ℝ)+1))*M*r*s^(L/2)+
      a^2*((H:ℝ)/(L:ℝ))*(1-(1+(L:ℝ)*(1-K))*K^L)/(((L:ℝ)+1)*(1-K)^2)
  centered (A w b d : ℝ) (hA : a ≤ A) (hw : s-r^2 ≤ w)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hd1 : d < 1) (hy : b/(1-d)<1)
    (hVw : (V:ℝ)*w ≤ d^2) (hbw : A^2*w ≤ b^2)
    (hnum : 2*(V:ℝ)*d^(L-1)+2*A^3/(((L:ℝ)-1)*(1-d)^3*(1-b/(1-d))^2) < 1) : False

abbrev CentroidEnvelope (L H : ℕ) (V logLB : ℚ) :=
  CentroidEnvelopeWithProduct L H V logLB 1

end Borcea.FiniteExclusions
