import Borcea.LowDegreeCoverPhysical
import Borcea.SeventeenTenths

namespace Borcea.LowDegreeCover

open BorceaVariance

/-- A rational tangent for the marked product. It suffices that the chosen
marked mass lies between one and the observed marked mass, on either side. -/
theorem marked_power_product {m : ℕ} (hm : 0<m) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    {t u : ℝ} (hbudget : ∑j,‖z j‖^t≤(m:ℝ)+1)
    (hu : 0<u) (hu' : u<(m:ℝ)+1) (hside : 0≤(u-1)*(‖z i‖^t-u)) :
    (∏j,‖z j‖)^t≤u*((((m:ℝ)+1)-u)/m)^m := by
  classical
  let mR : ℝ := m
  let v := (mR+1-u)/mR
  have mp : 0<mR := by dsimp [mR]; exact_mod_cast hm
  have hv : 0<v := div_pos (sub_pos.mpr hu') mp
  let b (j : Fin (m+1)) : ℝ := if j=i then u else v
  let x (j : Fin (m+1)) := ‖z j‖^t/b j
  have hb j : 0<b j := by dsimp [b]; split <;> assumption
  have hx j : 0≤x j := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hb j).le
  have sc : (∑j,x j)≤mR+1 := by
    rw [Fin.sum_univ_succAbove (fun j => ‖z j‖^t) i] at hbudget
    rw [Fin.sum_univ_succAbove x i]
    simp only [x,b,eq_self,if_true,Fin.succAbove_ne,if_false,← Finset.sum_div]
    have rem : (∑ j, ‖z (i.succAbove j)‖^t)≤mR+1-‖z i‖^t := by linarith only [hbudget]
    apply (add_le_add (le_refl _) (div_le_div_of_nonneg_right rem hv.le)).trans
    change ‖z i‖^t/u+(mR+1-‖z i‖^t)/v ≤ mR+1
    rw [div_add_div _ _ hu.ne' hv.ne',div_le_iff₀ (mul_pos hu hv)]
    dsimp only [v]
    apply (mul_le_mul_iff_of_pos_right mp).mp
    field_simp [mp.ne']
    nlinarith only [mul_nonneg (by linarith only [mp] : 0≤mR+1) hside]
  have pp := prod_le_mean_pow (Finset.univ : Finset (Fin (m+1))) x
    (by simp : 0<Finset.univ.card) (fun j _ => hx j)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at pp
  have maxOne : (∑j,x j)/(mR+1) ≤ 1 := (div_le_one (by linarith only [mp])).mpr sc
  have top := pp.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun j _ => hx j))
    (by linarith only [mp] : 0≤mR+1)) maxOne (m+1))
  rw [one_pow] at top
  simp only [x,Finset.prod_div_distrib] at top
  have factors : (∏j,b j)=u*v^m := by
    rw [Fin.prod_univ_succAbove b i]
    simp [b,Fin.succAbove_ne]
  rw [factors,div_le_one (mul_pos hu (pow_pos hv _))] at top
  rwa [← Real.finsetProd_rpow _ _ (fun j _ => norm_nonneg (z j)) _]

theorem Configuration.marked_product_section {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    {u : ℝ} (hu : 0<u) (hu' : u<(m:ℝ)+1) (hside : 0≤(u-1)*(w.a^(11/7:ℝ)-u)) :
    (∏j,‖w.z j‖)^(11/7:ℝ)≤u*((((m:ℝ)+1)-u)/m)^m := by
  refine marked_power_product hm w.z w.mark ?_ hu hu' ?_
  · simpa only [Nat.cast_add,Nat.cast_one] using MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
  · simpa only [w.atMark,Complex.norm_real,Real.norm_of_nonneg w.nonneg] using hside

end Borcea.LowDegreeCover
