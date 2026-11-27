import Borcea.EndpointHighDriftInterpolation
import Borcea.EndpointBridgeLogInterpolation

namespace Borcea.HighDrift
open BorceaVariance Set MeasureTheory

theorem interpPrice_nonnegative {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (h1 : A<1) (h2 : B<1) :
    0 ≤ interpPrice A B := by
  unfold interpPrice
  positivity [sub_pos.mpr h1,sub_pos.mpr h2]

theorem potential_from_anchor {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a t L : ℝ} (ha : 0≤a) (ha1 : a<1) (ht : 0≤t) (ht1 : t≤1)
    (hL : ‖originProduct q a 1‖≤Real.exp L) :
    ‖originProduct q a t‖≤Real.exp (t^2*L-
      (m:ℝ)*(mean q).re*t*(1-t)*a+
      ((m:ℝ)*secondMoment q)*t^2*(1-t)*a^3*interpPrice (t*a) a) := by
  let f (u : ℝ) (j : Fin m) := (1:ℂ)-(u:ℂ)*((a:ℂ)*q j)
  let W := (m:ℝ)*secondMoment q
  have hmpos : 0<(m:ℝ) := by exact_mod_cast hm
  have hw : ∑ j, ‖q j‖^2=W := sum_sq_eq_card_mul_secondMoment hm q
  have hW : 0≤W := hw ▸ Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  have hqa j : ‖(a:ℂ)*q j‖≤a := by rw [norm_mul,Complex.norm_of_nonneg ha]; exact mul_le_of_le_one_right ha (hq j)
  have hfactor (u : ℝ) (hu : 0≤u) (hu1 : u≤1) (j : Fin m) : 1-a≤‖f u j‖ := by
    have hn := norm_sub_norm_le (1:ℂ) ((u:ℂ)*((a:ℂ)*q j))
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hu] at hn
    exact (sub_le_sub_left ((mul_le_of_le_one_left (norm_nonneg _) hu1).trans (hqa j)) 1).trans hn
  have prod (u : ℝ) : originProduct q a u = ∏ j,f u j := by
    apply Finset.prod_congr rfl
    intro j _; dsimp [f]; ring
  have hlogs (u : ℝ) (hu : 0≤u) (hu1 : u≤1) :
      Real.log ‖originProduct q a u‖ = ∑ j,Real.log ‖f u j‖ := by
    rw [prod,norm_prod,Real.log_prod (fun j _ => ne_of_gt ((sub_pos.mpr ha1).trans_le (hfactor u hu hu1 j)))]
  have hC := interpPrice_nonnegative (mul_nonneg ht ha) ha ((mul_le_of_le_one_left ha ht1).trans_lt ha1) ha1
  have atom j : Real.log ‖f t j‖ ≤ t^2*Real.log ‖f 1 j‖-
      (t*(1-t)*a)*(q j).re + (t^2*(1-t)*a^3*interpPrice (t*a) a)*‖q j‖^2 := by
    have h := log_segment (hqa j) ha1 ht ht1
    have h3 : ‖(a:ℂ)*q j‖^3≤a^3*‖q j‖^2 := by
      rw [norm_mul,Complex.norm_of_nonneg ha,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (hq j) (by decide : 2≤3)) (pow_nonneg ha 3)
    have herr := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)) hC)
    dsimp only [f]
    simp only [Complex.ofReal_one,one_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h ⊢
    nlinarith only [h,herr]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => atom j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hw,←hlogs 1 zero_le_one le_rfl,←hlogs t ht ht1] at hsum
  have hR : (m:ℝ)*(mean q).re=∑j,(q j).re := by
    change (m:ℝ)*((∑j,(q j).re)/(m:ℝ))=_
    field_simp [hmpos.ne']
  have hpF : 0<‖originProduct q a t‖ := by
    rw [prod,norm_prod]; exact Finset.prod_pos (fun j _ => (sub_pos.mpr ha1).trans_le (hfactor t ht ht1 j))
  have hp1 : 0<‖originProduct q a 1‖ := by
    rw [prod,norm_prod]; exact Finset.prod_pos (fun j _ => (sub_pos.mpr ha1).trans_le (hfactor 1 zero_le_one le_rfl j))
  apply (Real.log_le_iff_le_exp hpF).mp
  change _ ≤ t^2*L-(m:ℝ)*(mean q).re*t*(1-t)*a+W*t^2*(1-t)*a^3*interpPrice (t*a) a
  nlinarith only [hsum,mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hp1).mpr hL) (sq_nonneg t),
    congrArg (fun x : ℝ => t*(1-t)*a*x) hR]

end Borcea.HighDrift


