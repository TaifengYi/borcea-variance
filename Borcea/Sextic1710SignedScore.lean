import Borcea.Sextic1710SignedGeometry
import BorceaVariance.SmallDegree.Phase

namespace Borcea.FiniteExclusions.SignedCoefficient
open BorceaVariance BorceaVariance.Certificate

def kernel (m : ℕ) (b : Box) : ℚ :=
  ((m:ℚ)+1)*(b.al*b.rl)*integralRat 2 (m-2) (1-b.ah*b.rh)

def error (m : ℕ) (b : Box) (d ε : ℚ) : ℚ :=
  let h := b.ah*b.rh
  ((m:ℚ)+1)*h*ε*(3*integralRat 2 (m-2) d+((m-2:ℕ):ℚ)*h*integralRat 3 (m-3) d)

def tail (m : ℕ) (b : Box) (d : ℚ) : ℚ :=
  let v := b.sh-b.rl^2
  ∑ k ∈ Finset.Ico 3 (m+1), upperRoot (b.ah^2*v*((k:ℚ)-1)/((m:ℚ)-1))^k*betaSum k (m-k) d

def score (m : ℕ) (b : Box) (M V H : ℚ) : ℚ :=
  let v := b.sh-b.rl^2
  let d := upperRoot (endpointSquare b V H)
  let ε := upperRoot (phaseSquare b H)
  M*b.rh*upperRoot b.sh^m+d^(m+1)+b.ah^2*m/2*v*error m b d ε+
    b.ah*b.rh*tail m b d-b.al^2*kernel m b*quadraticLower m b

theorem physical_kernel (m : ℕ) (b : Box) {a r : ℝ}
    (hl : 0 ≤ (b.al:ℝ)*(b.rl:ℝ)) (hlo : (b.al:ℝ)*(b.rl:ℝ) ≤ a*r)
    (hhi : a*r ≤ (b.ah:ℝ)*(b.rh:ℝ)) (hu : (b.ah:ℝ)*(b.rh:ℝ) ≤ 1) :
    0 ≤ (kernel m b:ℝ) ∧ (kernel m b:ℝ) ≤ realQuadraticKernel m (a*r) := by
  unfold kernel; push_cast only [Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
  rw [integralRat_cast]; push_cast
  have h0 := integralPolynomial_nonneg 2 (m-2) (sub_nonneg.mpr hu)
  exact ⟨mul_nonneg (mul_nonneg (by positivity) hl) h0,
    mul_le_mul (mul_le_mul_of_nonneg_left hlo (by positivity))
      (integral_polynomial_mono 2 (m-2) (sub_nonneg.mpr hu) (sub_le_sub_left hhi 1))
      h0 (mul_nonneg (by positivity) (hl.trans hlo))⟩

theorem physical_error (m : ℕ) (b : Box) {h : ℝ} {d ε : ℚ} (hh0 : 0 ≤ h)
    (hhi : h ≤ (b.ah:ℝ)*(b.rh:ℝ)) (hd : 0 ≤ (d:ℝ)) (hε : 0 ≤ (ε:ℝ)) :
    0 ≤ phaseError m h d ε ∧ phaseError m h d ε ≤ (error m b d ε:ℝ) := by
  have he := Certificate.phase_error_mono_h (m:=m) hh0 hhi hd hε
  convert he using 2
  unfold error phaseError
  push_cast only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one]
  rw [integralRat_cast,integralRat_cast]

theorem norm_le_upperRoot {z : ℂ} {x : ℚ} (h : ‖z‖^2 ≤ (x:ℝ)) : ‖z‖ ≤ (upperRoot x:ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast (upperRoot_spec x).1)).mp
  exact h.trans (by exact_mod_cast (upperRoot_spec x).2)

private theorem power_bound {x : ℝ} {y : ℚ} (hx : 0 ≤ x) (hy : x ≤ (y:ℝ)) (k : ℕ) :
    x^((k:ℝ)/2) ≤ ((upperRoot y:ℚ):ℝ)^k := by
  have hu : 0 ≤ (upperRoot y:ℝ) := by exact_mod_cast (upperRoot_spec y).1
  have h := Real.rpow_le_rpow hx (hy.trans (show (y:ℝ) ≤ (upperRoot y:ℝ)^2 by exact_mod_cast (upperRoot_spec y).2))
    (by positivity : (0:ℝ)≤(k:ℝ)/2)
  rw [← Real.rpow_natCast (upperRoot y:ℝ) 2,← Real.rpow_mul hu,
    show (2:ℕ)*((k:ℝ)/2)=(k:ℝ) by push_cast; ring,Real.rpow_natCast] at h
  exact h

theorem physical_tail {m : ℕ} (hm : 2≤m) (b : Box) (a : ℝ) (q : Fin m → ℂ) {d : ℚ}
    (ha : 0≤a) (hA : a≤b.ah) (hD : 0 ≤ (d:ℝ))
    (hv : centeredVariance q ≤ (b.sh:ℝ)-(b.rl:ℝ)^2) :
    ∑ k ∈ Finset.Ico 3 (m+1),
      (a^2*centeredVariance q*((k:ℝ)-1)/((m:ℝ)-1))^((k:ℝ)/2)*
        integralPowerSum k (m-k) d ≤ (tail m b d:ℝ) := by
  let v := b.sh-b.rl^2
  have hv0 := centeredVariance_nonneg (by omega : 0<m) q
  have hv' : centeredVariance q ≤ (v:ℝ) := by simpa [v] using hv
  have hmR : 0≤(m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤m by omega))
  dsimp only [tail]; push_cast only [Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]
  apply Finset.sum_le_sum; intro k hk
  have hk0 : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤k by have := (Finset.mem_Ico.mp hk).1; omega))
  have hbase := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ ha hA 2) hv' hv0 (sq_nonneg _)) hk0) hmR
  have hr := power_bound (x:=a^2*centeredVariance q*((k:ℝ)-1)/((m:ℝ)-1))
    (y:=b.ah^2*v*((k:ℚ)-1)/((m:ℚ)-1)) (by positivity) (by push_cast; exact hbase) k
  have hsum : (betaSum k (m-k) d:ℝ) = integralPowerSum k (m-k) d := by simp [betaSum,integralPowerSum]
  rw [hsum]
  apply mul_le_mul_of_nonneg_right hr
  unfold integralPowerSum; positivity

end Borcea.FiniteExclusions.SignedCoefficient