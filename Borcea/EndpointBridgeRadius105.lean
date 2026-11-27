import Borcea.EndpointBridgeSignedPrefixSound
import Borcea.EndpointBridgeLogPanels
import Borcea.EndpointModerateFifteenComplete
import Borcea.EndpointTenthFockComplete
import Borcea.EndpointBridgeSignedPrefixCells1
import Borcea.EndpointBridgeSignedPrefixCells2
import Borcea.EndpointBridgeSignedPrefixCells3
import Borcea.EndpointBridgeSignedPrefixCells4
import Borcea.EndpointBridgeSignedPrefixCells5
import Borcea.EndpointBridgeSignedPrefixCells6
import Borcea.EndpointBridgeSignedPrefixCells7
import Borcea.EndpointBridgeSignedPrefixCells8

namespace Borcea.CompactFock.SignedPrefix
open BorceaVariance

theorem completed : Covered (105/1000) ⟨14400/1000,66500/1000⟩ ⟨164/1000,3/4⟩ :=
  splitX (16800/1000) box1 (splitX (19500/1000) box2 (splitX (21500/1000) box3 (splitX 24 box4 (splitX 28 box5 (splitX 35 box6 (splitX 45 box7 (box8)))))))

end Borcea.CompactFock.SignedPrefix

namespace Borcea
open BorceaVariance CompactFock.SignedPrefix

/-- A normalized counterexample at any degree from 300 has marked radius greater than 0.105. -/
theorem EndpointViolation.radius_gt_105_milli_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    105/1000<a := by
  by_contra! hA
  have h0 := (v.tenth_radius_gt_from300 hm ζ hζ).le
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := mean q
  have hp := v.radius_pos
  have hmR : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  by_cases hd : 6*μ.re≤a*s
  · exact v.moderate_fifteen_exclusion hm h0 (by linarith only [hA]) ζ hζ hd
  have high : a*s/6≤μ.re := by linarith only [hd]
  by_cases h6 : 6000≤m
  · exact v.inner_positive_drift_6000 h6 h0 (by linarith only [hA]) ζ hζ high
  have hs := (v.compact_inner_mass_floor hm h0 (by linarith only [hA]) ζ hζ).1
  have hs0 : 984/1000≤s := by nlinarith only [hs,pow_le_pow_left₀ hp.le hA 2]
  have hcap := (v.gaussian_reciprocal_moments (by omega) ζ hζ).1
  change (∑j,‖q j‖^2)≤(m:ℝ) at hcap
  rw [sum_sq_eq_card_mul_secondMoment (by omega) q] at hcap
  have hs1 : s≤1 := (mul_le_mul_iff_right₀ hmR).mp (show (m:ℝ)*s≤(m:ℝ)*1 by linarith only [hcap])
  have hdU := v.fifth_drift_lt_from300 hm (by linarith only [hA]) ζ hζ
  obtain ⟨X,R,n,j,k,hX,hR,hv⟩ := completed ((m:ℝ)*a^2) (μ.re/a) (by
    constructor
    · have H := (CompactFock.compact_mass_thresholds hm v ζ hζ h0 (by linarith only [hA])).2.1 (by linarith only [hA])
      push_cast
      linarith only [H]
    · push_cast
      nlinarith only [mul_le_mul (show (m:ℝ)≤6000 by exact_mod_cast (show m≤6000 by omega))
        (pow_le_pow_left₀ hp.le hA 2) (sq_nonneg _) (by norm_num : (0:ℝ)≤6000)]) (by
    constructor
    · push_cast
      apply (le_div_iff₀ hp).mpr
      nlinarith only [high,mul_le_mul_of_nonneg_right hs0 hp.le]
    · push_cast
      apply (div_le_iff₀ hp).mpr
      change μ.re<3/4*a*s at hdU
      nlinarith only [hdU,mul_le_mul_of_nonneg_left hs1 hp.le])
  exact exclude hm v ζ hζ h0 (by simpa using hA) (by norm_num) hX hR hv

end Borcea
