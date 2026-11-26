import Borcea.Sextic1710ScanData
import Borcea.LowDegreeVarianceScanData
import Borcea.Sextic1710SlabData

namespace Borcea.VarianceScan

/-- Degree-specific caps from the unconditional centered moment scan. -/
def ordinaryCap : ℕ → ℚ
  | 5 => 118240/100000
  | 6 => 123717/100000
  | 7 => 128506/100000
  | 8 => 132740/100000
  | 9 => 136528/100000
  | 10 => 139953/100000
  | 11 => 143077/100000
  | 12 => 145950/100000
  | 13 => 148609/100000
  | 14 => 151085/100000
  | 15 => 153402/100000
  | 16 => 155581/100000
  | 17 => 157637/100000
  | 18 => 159584/100000
  | 19 => 161433/100000
  | 20 => 163195/100000
  | 21 => 164878/100000
  | 22 => 166489/100000
  | 23 => 168034/100000
  | _ => 0

theorem ordinaryCap_sound {n : ℕ} (hn : 5≤n) (hn' : n≤23) (z : Fin n → ℂ)
    (hz : ∑ j,z j=0) (hv : variance (17/10) z < 1) :
    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ (ordinaryCap n:ℝ) := by
  interval_cases n
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_5 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_6 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_7 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_8 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_9 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_10 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_11 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_12 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_13 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_14 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_15 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_16 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_17 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_18 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_19 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_20 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_21 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_22 z hz hv
  · simpa only [ordinaryCap,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using variance_cap_23 z hz hv

/-- Combined unconditional and product-slab quadratic cap for normalized
counterexamples in degrees five through twenty-three. -/
theorem ordinarySlabCap_sound {n : ℕ} (hn : 5≤n) (hn' : n≤23) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑j,z j=0) (hc : ∑j,dist (z j) c^(17/10:ℝ)<n) {M : ℚ}
    (hM : (M:ℝ) ≤ ∏j,‖z j‖) :
    (∑j,‖z j‖^2)/(n:ℝ) ≤ (slabCap n M (ordinaryCap n):ℝ) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hv : variance (17/10) z < 1 := by
    apply (ciInf_le (f:=fun d : ℂ => ((∑j,dist (z j) d^(17/10:ℝ))/(n:ℝ))^((17/10:ℝ)⁻¹))
      ⟨0,by rintro _ ⟨d,rfl⟩; positivity⟩ c).trans_lt
    exact Real.rpow_lt_one (by positivity) ((div_lt_one hp).2 hc) (by norm_num)
  have ht := MomentCertificate.seventeenTenths_sharpBudget z c hz (by simpa only [dist_eq_norm] using hc.le)
  exact slabCap_sound (by omega) z hM ht (ordinaryCap_sound hn hn' z hz hv)

end Borcea.VarianceScan
