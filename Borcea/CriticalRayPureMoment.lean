import Borcea.CriticalRayTransfer

namespace Borcea.FiniteExclusions.CriticalRayCertificate
open BorceaVariance

private theorem inv_power_band {m M num den : ℕ} (hM : m≤M) (hd : 0<den)
    {b : ℝ} (hb : 0≤b) (hpow : b^den*((M:ℝ)+1)^num ≤ 1) :
    b≤((m:ℝ)+1)^(-(num/den):ℝ) := by
  have hMp : (m:ℝ)≤M := by exact_mod_cast hM
  have hpos : 0<(m:ℝ)+1 := by positivity
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  have he : (-(num/den):ℝ)*den= -num := by
    have hden : (den:ℝ)≠0 := by exact_mod_cast hd.ne'
    field_simp
  rw [← Real.rpow_mul_natCast hpos.le,he,Real.rpow_neg hpos.le,Real.rpow_natCast,← one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le (add_le_add_left hMp 1) num)
    (pow_nonneg hb den)).trans hpow

private theorem scaled_budget_lower {m M : ℕ} (hm : 0<m) (hM : m≤M)
    {k b p u U : ℝ} (hk : 0≤k) (hb : 0≤b) (hp : b≤p) (hu : 0≤u) (hU : u≤U) :
    k*b*u/M ≤ k*p*U/m := by
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hmM : (m:ℝ)≤M := by exact_mod_cast hM
  exact (div_le_div_of_nonneg_left (by positivity) hmp hmM).trans
    (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hp hk) hU hu
      (mul_nonneg hk (hb.trans hp))) hmp.le)

theorem primary_budget_le {m M : ℕ} (hm : 0<m) (hM : m≤M) {U u b : ℝ}
    (hu : 0≤u) (hU : u≤U) (hb : 0≤b) (hpow : b^11*((M:ℝ)+1)^3 ≤ 1) :
    criticalBudget1710 false m U ≤ 1-(22/49)*b*u/M := by
  dsimp only [criticalBudget1710,ite_false]
  apply sub_le_sub_left
  exact scaled_budget_lower hm hM (by norm_num) hb (inv_power_band hM (by decide) hb hpow) hu hU

theorem secondary_budget_le_of_lower {m M : ℕ} (hm : 0<m) (hM : m≤M) {U u b : ℝ}
    (hu : 0≤u) (hU : u≤U) (hb : 0≤b) (hpow : b^275*((M:ℝ)+1)^63 ≤ 1) :
    criticalBudget1710 true m U ≤ 101/100-(328/625)*b*u/M := by
  dsimp only [criticalBudget1710,ite_true]
  apply sub_le_sub_left
  exact scaled_budget_lower hm hM (by norm_num) hb (inv_power_band hM (by decide) hb hpow) hu hU

/-- A rational lower witness for the centered variance correction gives a
uniform secondary budget on every degree in a finite band. -/
theorem secondary_budget_le {m M : ℕ} (hm : 0<m) (hM : m≤M) {U b : ℝ} (hU : 1≤U)
    (hb : 0≤b) (hpow : b^275*((M:ℝ)+1)^63 ≤ 1) :
    criticalBudget1710 true m U ≤ 101/100-(328/625)*b/M := by
  simpa only [mul_one] using secondary_budget_le_of_lower hm hM zero_le_one hU hb hpow

/-- A row with zero logarithm coefficient gives an affine bound from any
verified upper bound for the secondary critical moment. -/
theorem Witness.secondary_floor_of_budget (w : Witness) (hw : w.valid=true) {m : ℕ} (hm : 0<m)
    (hM : m≤299) (ht : (exponent w.row:ℝ)=criticalExponent1710 true) (hh : w.row.h=0)
    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j,z j=0) (hcost : ∑ j,‖z j-c‖^(17/10:ℝ) ≤ (m+1:ℕ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hfar : ∀ j,1≤‖(a:ℂ)-ζ j‖) (haA : (w.row.A:ℝ)≤a) (haB : a≤(w.row.B:ℝ))
    {T : ℝ} (hT : criticalBudget1710 true m ((∑ k,‖z k‖^2)/((m:ℝ)+1)) ≤ T) :
    (w.row.C:ℝ)+w.row.c₁*a+w.row.c₂*secondMoment (reciprocalFamily a ζ)-w.row.L*T ≤
      (mean (reciprocalFamily a ζ)).re := by
  let J := (∑ k,Real.log ‖(a:ℂ)-ζ k‖)/(m:ℝ)
  have h := w.physical1710 hw hm hM true ht a ha ha₄ z c hz hcost ζ hζ hfar haA haB (J:=J) le_rfl
  dsimp only at h
  rw [hh,Rat.cast_zero,zero_mul,sub_zero] at h
  obtain ⟨_,_,_,hL,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1
  have hL' : (0:ℝ)≤w.row.L := by exact_mod_cast hL
  apply le_trans _ h
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hT hL') _

end Borcea.FiniteExclusions.CriticalRayCertificate
