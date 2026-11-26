import Borcea.SupportRational
import Mathlib.Tactic.Rify
import Borcea.QuadraticClearance
import Borcea.SeventeenTenths

namespace Borcea.VarianceScan
open FiniteExclusions.Support

structure SlabRow where
  mass : ℚ
  x : ℚ
  logX : ℚ
  logInv : ℚ
  power : ℚ
  excess : ℚ

def SlabRow.valid (r : SlabRow) : Bool :=
  let t : ℚ := 11/7
  let s : ℚ := 14/11
  let d := r.x-1-r.logX
  let f := r.power-1-s*(r.x-1)
  logUpperOK r.x r.logX && logUpperOK (1/r.mass) r.logInv && decide
    (0<r.mass ∧ 1<r.x ∧ 0≤r.logInv ∧ 0<d ∧ t*r.logInv≤d ∧
     0≤r.power ∧ r.x^14≤r.power^11 ∧ 0≤f ∧ t*r.logInv*f≤r.excess*d)

theorem SlabRow.sound {r : SlabRow} (h : r.valid=true) {n : ℕ} (hn : 0<n) (z : Fin n → ℂ)
    (hM : (r.mass:ℝ) ≤ ∏ j, ‖z j‖) (hcost : ∑ j, ‖z j‖^(11/7:ℝ) ≤ n) :
    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ 1+(r.excess:ℝ)/(n:ℝ) := by
  simp only [SlabRow.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hlogX,hlogL⟩, hMpos,hX,hinv,hd0,hbound,hpow0,hpow,hf0,hexcess⟩ := h
  have hm : 0<(r.mass:ℝ) := by exact_mod_cast hMpos
  have hx : 1<(r.x:ℝ) := by exact_mod_cast hX
  have hInv : -Real.log (r.mass:ℝ) ≤ (r.logInv:ℝ) := by
    have hLog := logUpper_sound hlogL (x:=(r.mass:ℝ)⁻¹) (inv_pos.mpr hm) (by push_cast; rw [one_div])
    simpa using hLog
  have hLogX : Real.log (r.x:ℝ) ≤ (r.logX:ℝ) := logUpper_sound hlogX (zero_lt_one.trans hx) le_rfl
  have hd : (r.x:ℝ)-1-(r.logX:ℝ) ≤ logDeficit (r.x:ℝ) := by unfold logDeficit; linarith
  have hd' : 0 < (r.x:ℝ)-1-(r.logX:ℝ) := by exact_mod_cast hd0
  have hbound' : (11/7:ℝ)*(r.logInv:ℝ) ≤ (r.x:ℝ)-1-(r.logX:ℝ) := by rify at hbound; exact hbound
  have hcap : -(11/7:ℝ)*Real.log r.mass ≤ logDeficit (r.x:ℝ) := by linarith only [hInv,hbound',hd]
  have phys := product_slab_variance_cap hn z (t:=11/7) (by norm_num) (by norm_num) hm hM hcost hx (Or.inr hcap)
  norm_num only [show (2:ℝ)/(11/7)=14/11 by norm_num] at phys
  apply phys.trans
  apply add_le_add_right; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hpow' : (r.x:ℝ)^(14/11:ℝ) ≤ (r.power:ℝ) := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (le_of_lt (zero_lt_one.trans hx)) _) (by exact_mod_cast hpow0)
      (by decide : (11:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (le_of_lt (zero_lt_one.trans hx))]
    norm_num; exact_mod_cast hpow
  have hF : powerDeficit (14/11) (r.x:ℝ) ≤ (r.power:ℝ)-1-(14/11:ℝ)*((r.x:ℝ)-1) := by
    unfold powerDeficit; linarith only [hpow']
  have hF0 : 0 ≤ (r.power:ℝ)-1-(14/11:ℝ)*((r.x:ℝ)-1) := by rify at hf0; exact hf0
  have hUp := div_le_div₀ hF0 hF hd' hd
  have hK : 0≤powerDeficit (14/11) (r.x:ℝ)/logDeficit (r.x:ℝ) :=
    div_nonneg (by
      have h := one_add_mul_self_le_rpow_one_add (s := (r.x:ℝ)-1) (by linarith) (by norm_num : (1:ℝ)≤14/11)
      rw [show (1:ℝ)+(r.x-1)=r.x by ring] at h
      unfold powerDeficit; linarith only [h]) (hd'.trans_le hd).le
  have hProd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by norm_num : 0≤(11/7:ℝ))) hK
  have hInv0 : 0≤(r.logInv:ℝ) := by exact_mod_cast hinv
  have hDiv := mul_le_mul_of_nonneg_right hUp (mul_nonneg (by norm_num : 0≤(11/7:ℝ)) hInv0)
  have he' : (11/7:ℝ)*(r.logInv:ℝ)*((r.power:ℝ)-1-(14/11:ℝ)*((r.x:ℝ)-1)) ≤
      (r.excess:ℝ)*((r.x:ℝ)-1-(r.logX:ℝ)) := by rify at hexcess; exact hexcess
  have he := (div_le_iff₀ hd').mpr he'
  calc
    _ = _ := by rw [neg_mul,mul_neg (11/7:ℝ)]
    _ ≤ _ := hProd
    _ ≤ _ := hDiv
    _ = _ := by rw [div_mul_eq_mul_div,mul_comm _ ((11/7:ℝ)*(r.logInv:ℝ))]
    _ ≤ _ := he

end Borcea.VarianceScan