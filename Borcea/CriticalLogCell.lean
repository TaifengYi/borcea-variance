import Borcea.FiniteLogRadius
import Borcea.SmallPositiveDrift

namespace Borcea.FiniteExclusions
open BorceaVariance

noncomputable def criticalLogFloor (al ah V diff L : ℝ) := al-(ah^2+V-1)/12-(11/6)*(max 0 diff/L)

theorem physical_critical_log_sum {m : ℕ} (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ}
    (hi : z i=(a:ℂ)) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) :
    Real.log ‖(rootPoly z).derivative.eval (z i)‖-Real.log ((m:ℝ)+1) = ∑ j, Real.log ‖(a:ℂ)-ζ j‖ := by
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  have hDp : 0<D := zero_lt_one.trans_le (Finset.one_le_prod (fun j _ => hf j))
  have hd := norm_derivative_eq_critical_product z (z i)
  rw [← hζ] at hd
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
    hi,dist_eq_norm,Nat.cast_add,Nat.cast_one] at hd
  change ‖(rootPoly z).derivative.eval (a:ℂ)‖ = ((m:ℝ)+1)*D at hd
  rw [hi,hd,Real.log_mul (by positivity) hDp.ne',add_sub_cancel_left]
  exact Real.log_prod (fun j _ => (zero_lt_one.trans_le (hf j)).ne')

/-- A physical derivative log bound gives a signed mean cutoff and an
endpoint-factor energy cutoff on a whole degree and radius box. -/
theorem critical_log_cell {m L : ℕ} (hL : 0<L) (hLm : L≤m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a al ah rh sh V diff : ℝ}
    (ha : 0≤a) (hal : al≤a) (hah : a≤ah) (hi : z i=(a:ℂ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hc : ∑ j, ζ j=0) (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) (hV : secondMoment ζ ≤ V)
    (hr : ‖mean (reciprocalFamily a ζ)‖≤rh) (hs : secondMoment (reciprocalFamily a ζ)≤sh)
    (ht : Real.log ‖(rootPoly z).derivative.eval (z i)‖-Real.log ((m:ℝ)+1) ≤ diff) :
    let q := reciprocalFamily a ζ
    let R := criticalLogFloor al ah V diff L
    R≤(mean q).re ∧ R≤rh ∧ (factorMean q a 1)^2 ≤ 1+ah^2*sh-2*min (al*R) (ah*R) := by
  let q := reciprocalFamily a ζ
  let R := criticalLogFloor al ah V diff L
  have hm : 0<m := hL.trans_le hLm
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hmR : (L:ℝ)≤m := by exact_mod_cast hLm
  have hl := (physical_critical_log_sum z i hi ζ hζ hf).symm.le.trans ht
  have hJ := (div_le_div_of_nonneg_right (hl.trans (le_max_right 0 diff))
    (hLp.le.trans hmR)).trans (div_le_div_of_nonneg_left (le_max_left 0 diff) hLp hmR)
  have hsign := critical_log_real hm a ζ hc hf hV hJ
  have hsq := pow_le_pow_left₀ ha hah 2
  have hR : R≤(mean q).re := by dsimp only [R,criticalLogFloor]; linarith only [hsign,hal,hsq]
  have hs0 := QuadraticTangZhang.secondMoment_nonneg q
  have hbound := factorMean_sq_le_beta hm q a 1
  simp only [beta,one_pow,mul_one] at hbound
  change (factorMean q a 1)^2 ≤ 1-2*a*(mean q).re+a^2*secondMoment q at hbound
  have hprod : min (al*R) (ah*R) ≤ a*R := by
    rcases le_total 0 R with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hal h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hah h)
  refine ⟨hR,(hR.trans (Complex.re_le_norm _)).trans hr,?_⟩
  change (factorMean q a 1)^2 ≤ 1+ah^2*sh-2*min (al*R) (ah*R)
  nlinarith only [hbound,hprod,mul_le_mul_of_nonneg_left hR ha,
    mul_le_mul hsq hs hs0 (sq_nonneg ah)]

/-- A rational Jensen lower bound on the physical log of the critical
distance product. It is stronger than the linear bound throughout s<1. -/
theorem critical_log_jensen_cell {m L : ℕ} (hL : 0<L) (hLm : L≤m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a sh diff : ℝ} (hi : z i=(a:ℂ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) (hs : secondMoment (reciprocalFamily a ζ)≤sh)
    (ht : Real.log ‖(rootPoly z).derivative.eval (z i)‖-Real.log ((m:ℝ)+1) ≤ diff) :
    (L:ℝ)*(1-sh) ≤ (1+sh)*diff := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let y (j : Fin m) := ‖q j‖^2
  let d (j : Fin m) := ‖(a:ℂ)-ζ j‖
  have hm := hL.trans_le hLm
  have h0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hsu : s≤1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin m) _ =>
      pow_le_pow_left₀ (norm_nonneg (q j)) ((norm_inv _).trans_le (inv_le_one_of_one_le₀ (hf j))) 2)
    simp only [sum_sq_eq_card_mul_secondMoment hm,one_pow,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    apply (mul_le_mul_iff_right₀ (by exact_mod_cast hm : (0:ℝ)<m)).mp
    simpa only [mul_one] using h
  have hp (j : Fin m) : (1-s)*(1+s)-2*(y j-s) ≤ (1+s)^2*Real.log (d j) := by
    have hd : 1≤d j := hf j
    have hd0 : 0<d j := zero_lt_one.trans_le hd
    have hy : 0≤y j := sq_nonneg _
    have hy' : y j=(d j)⁻¹^2 := by simp [y,d,q,reciprocalFamily]
    have he := Real.le_log_one_add_of_nonneg (show 0≤(d j)^2-1 by nlinarith)
    rw [add_sub_cancel,Real.log_pow] at he
    have ht' : (1-y j)/(1+y j) ≤ Real.log (d j) := by
      have hratio : (1-y j)/(1+y j)=((d j)^2-1)/((d j)^2+1) := by
        rw [hy']; field_simp
      rw [hratio]
      rw [show d j^2-1+2=d j^2+1 by ring] at he
      norm_num only [Nat.cast_ofNat] at he
      linear_combination he / 2
    apply le_trans _ (mul_le_mul_of_nonneg_left ht' (sq_nonneg (1+s)))
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0<1+y j)]
    nlinarith only [sq_nonneg (y j-s)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hp j)
  have hys : ∑ j,y j=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm q
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,hys] at hsum
  have hl : (∑ j, Real.log (d j)) ≤ diff :=
    (physical_critical_log_sum z i hi ζ hζ hf).symm.le.trans ht
  have hdif := (Finset.sum_nonneg (s:=Finset.univ) (fun j _ => Real.log_nonneg (hf j))).trans hl
  have hst : (m:ℝ)*(1-s) ≤ (1+s)*diff := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0<1+s)).mp
    nlinarith only [hsum,mul_le_mul_of_nonneg_left hl (sq_nonneg (1+s))]
  have hLm' : (L:ℝ)≤m := by exact_mod_cast hLm
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1) (Nat.cast_nonneg L))
  apply (mul_le_mul_of_nonneg_right hLm' (sub_nonneg.mpr hsu)).trans
  exact hst.trans (mul_le_mul_of_nonneg_right (add_le_add_right hs 1) hdif)

end Borcea.FiniteExclusions
