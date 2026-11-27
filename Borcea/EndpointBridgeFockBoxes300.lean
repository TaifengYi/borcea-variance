import Borcea.EndpointBridgeFockBounded

namespace Borcea.CompactFock
open BorceaVariance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_187_300 : price (187/1000) 300 (1035/100)<1 := by decide +kernel

private theorem cell_120_300 : price (120/1000) 300 (1080/100)<1 := by decide +kernel

private theorem cell_120_750 : price (120/1000) 750 (1370/100)<1 := by decide +kernel

private theorem cell_120_951 : price (120/1000) 951 (1440/100)<1 := by decide +kernel

private theorem cell_140_300 : price (140/1000) 300 (1065/100)<1 := by decide +kernel

private theorem cell_140_544 : price (140/1000) 544 (1230/100)<1 := by decide +kernel

private theorem cell_140_628 : price (140/1000) 628 (1300/100)<1 := by decide +kernel

private theorem cell_160_300 : price (160/1000) 300 (1055/100)<1 := by decide +kernel

private theorem cell_160_411 : price (160/1000) 411 (1165/100)<1 := by decide +kernel

private theorem cell_180_300 : price (180/1000) 300 (1040/100)<1 := by decide +kernel

private theorem cell_180_321 : price (180/1000) 321 (1060/100)<1 := by decide +kernel

/-- A physical violation on the inner compact annulus must have large mass.
The stronger assertions retain the marked radius in the ordinary Fock probe. -/
theorem compact_mass_thresholds {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hA : a≤1/5) :
    let X := (m:ℝ)*a^2
    1035/100 < X ∧ (a≤12/100 → 1440/100<X) ∧ (a≤14/100 → 1300/100<X) ∧
      (a≤16/100 → 1165/100<X) ∧ (a≤18/100 → 1060/100<X) := by
  let X := (m:ℝ)*a^2
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have cell (A N U : ℚ) (h1 : a≤A) (h2 : (A:ℝ)≤1/5) (h3 : 0<(N:ℝ))
      (h4 : (N:ℝ)≤(m:ℝ)+1) (h5 : U≤16) (h6 : price A N U<1) : (U:ℝ)<X := by
    by_contra! bad
    exact exclude hm v ζ hζ ha h1 h2 h3 h4 bad h5 h6
  have lift (A N U : ℝ) (h1 : a≤A) (h2 : 0≤N-1) (h3 : (N-1)*A^2≤U) (h4 : U<X) :
      N≤(m:ℝ)+1 := by
    by_contra! bad
    have hh := mul_le_mul (show (m:ℝ)≤N-1 by linarith) (pow_le_pow_left₀ v.radius_pos.le h1 2) (sq_nonneg _) h2
    change U<(m:ℝ)*a^2 at h4
    linarith only [hh,h3,h4]
  have init : 1035/100<X := by
    by_contra! bad
    have ha' : a≤187/1000 := by
      by_contra! hh
      have bound := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤187/1000) hh.le 2) (by norm_num) (by positivity)
      change (m:ℝ)*a^2≤1035/100 at bad
      linarith only [bound,bad]
    have h := cell _ _ _ (by norm_num; linarith only [ha']) (by norm_num) (by norm_num)
      (by norm_num; linarith only [hmR]) (by norm_num) cell_187_300
    norm_num at h; linarith
  refine ⟨init, ?_, ?_, ?_, ?_⟩
  · intro hrad
    have h1080 : 1080/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; linarith only [hmR]) (by norm_num) cell_120_300
      norm_num at h ⊢; exact h
    have h1370 : 1370/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; apply lift (120/1000) 750 (1080/100) (by linarith only [hrad]) (by norm_num) (by norm_num) h1080) (by norm_num) cell_120_750
      norm_num at h ⊢; exact h
    have h1440 : 1440/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; apply lift (120/1000) 951 (1370/100) (by linarith only [hrad]) (by norm_num) (by norm_num) h1370) (by norm_num) cell_120_951
      norm_num at h ⊢; exact h
    exact h1440
  · intro hrad
    have h1065 : 1065/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; linarith only [hmR]) (by norm_num) cell_140_300
      norm_num at h ⊢; exact h
    have h1230 : 1230/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; apply lift (140/1000) 544 (1065/100) (by linarith only [hrad]) (by norm_num) (by norm_num) h1065) (by norm_num) cell_140_544
      norm_num at h ⊢; exact h
    have h1300 : 1300/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; apply lift (140/1000) 628 (1230/100) (by linarith only [hrad]) (by norm_num) (by norm_num) h1230) (by norm_num) cell_140_628
      norm_num at h ⊢; exact h
    exact h1300
  · intro hrad
    have h1055 : 1055/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; linarith only [hmR]) (by norm_num) cell_160_300
      norm_num at h ⊢; exact h
    have h1165 : 1165/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; apply lift (160/1000) 411 (1055/100) (by linarith only [hrad]) (by norm_num) (by norm_num) h1055) (by norm_num) cell_160_411
      norm_num at h ⊢; exact h
    exact h1165
  · intro hrad
    have h1040 : 1040/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; linarith only [hmR]) (by norm_num) cell_180_300
      norm_num at h ⊢; exact h
    have h1060 : 1060/100<X := by
      have h := cell _ _ _ (by norm_num; linarith only [hrad]) (by norm_num) (by norm_num)
        (by norm_num; apply lift (180/1000) 321 (1040/100) (by linarith only [hrad]) (by norm_num) (by norm_num) h1040) (by norm_num) cell_180_321
      norm_num at h ⊢; exact h
    exact h1060

end Borcea.CompactFock

