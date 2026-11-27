import Borcea.EndpointInnerSignedHighCell

namespace Borcea.InnerRadial
open BorceaVariance InnerSignedAnnulus

theorem signed_product_bound {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {r Y : ℝ} (ha1 : a<1) (hr : 0<r)
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hY : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a t‖ ≤ Real.exp (-Y*max 0 (phase a (secondMoment q) r t)) := by
  let q := reciprocalFamily a ζ
  let W := (m:ℝ)*secondMoment q
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1;rw [norm_inv];exact inv_le_one_of_one_le₀
      (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have hp := v.radius_pos
  have hW := sum_sq_eq_card_mul_secondMoment hm q
  change ∑j,‖q j‖^2=W at hW
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hs : 0<secondMoment q := by
    obtain ⟨_,lo,_,_,_,_,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
    change (m:ℝ)≤(1+a)^2*(∑j,‖q j‖^2) at lo
    rw [hW] at lo
    have h := pos_of_mul_pos_right (hm'.trans_le lo) (sq_nonneg (1+a))
    exact pos_of_mul_pos_right h hm'.le
  have hw := mul_pos hm' hs
  have hr' : ∑j,(q j).re=a*W*r := by
    change (∑j,(q j).re)/(m:ℝ)=r*a*secondMoment q at hR
    dsimp only [W];nlinarith only [(div_eq_iff hm'.ne').mp hR]
  have hJ := (v.gaussian_reciprocal_moments hm ζ hζ).2.2.2.1
  rw [Complex.re_sum] at hJ
  have hEnd := v.segment_factor_budget hm ζ hζ hp.le le_rfl
  have he := eliminated_product q hq hp ha1 hs hw rfl hW hr hr' hJ hEnd ht ht1
  have hprod : ‖originProduct q a t‖≤Real.exp (-Y*max 0 (phase a (secondMoment q) r t)) := by
    rcases le_total 0 (phase a (secondMoment q) r t) with hh|hh
    · rw [max_eq_right hh,hY];exact he
    · rw [max_eq_left hh,mul_zero,Real.exp_zero]
      exact v.tenth_product_le_one hm ζ hζ ht ht1
  exact hprod

theorem interpolated_product_bound {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀ j,‖q j‖≤1)
    {a t C L p : ℝ} (ha : 0≤a) (ha1 : a<1) (ht : 0≤t) (ht1 : t≤1)
    (hC : a≤C*(3*(1-a)^2)) (hC0 : 0≤C)
    (hL : Real.log ‖originProduct q a 1‖ ≤ -L)
    (hp : p*a*secondMoment q≤(mean q).re) :
    let Y := (m:ℝ)*a^2*secondMoment q
    ‖originProduct q a t‖ ≤
      Real.exp (-L*t^2-Y*t*(1-t)*(p-C*t)) := by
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
  have atom j : Real.log ‖f t j‖ ≤ t^2*Real.log ‖f 1 j‖ - (t*(1-t)*a)*(q j).re +
      (t^2*(1-t)*a^2*C)*‖q j‖^2 := by
    have h := log_segment_quadratic_interpolation ((hqa j).trans_lt ha1) ht ht1
    have hpos : 0<1-‖(a:ℂ)*q j‖ := sub_pos.mpr ((hqa j).trans_lt ha1)
    have hden : 3*(1-a)^2≤3*(1-‖(a:ℂ)*q j‖)^2 := by
      nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr ha1.le) (sub_le_sub_left (hqa j) 1) 2]
    have h3 : ‖(a:ℂ)*q j‖^3 ≤ a^2*‖q j‖^2*(C*(3*(1-‖(a:ℂ)*q j‖)^2)) := by
      rw [pow_succ,norm_mul,Complex.norm_of_nonneg ha,mul_pow]
      calc _ ≤ a^2*‖q j‖^2*a := by
                 nlinarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha (hq j)) (mul_nonneg (sq_nonneg a) (sq_nonneg ‖q j‖))]
           _ ≤ _ := by
             simpa only [norm_mul,Complex.norm_of_nonneg ha] using
               mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_left hden hC0)) (mul_nonneg (sq_nonneg a) (sq_nonneg ‖q j‖))
    have herr : t^2*(1-t)*‖(a:ℂ)*q j‖^3/(3*(1-‖(a:ℂ)*q j‖)^2)≤(t^2*(1-t)*a^2*C)*‖q j‖^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1))]
    dsimp only [f]
    simp only [Complex.ofReal_one,one_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h ⊢
    linarith only [h,herr]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => atom j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hw,←hlogs 1 zero_le_one le_rfl,←hlogs t ht ht1] at hsum
  have hre : p*a*W≤∑ j,(q j).re := by
    change p*a*secondMoment q ≤ (∑ j,(q j).re)/(m:ℝ) at hp
    dsimp only [W]; linarith only [(le_div_iff₀ hmpos).mp hp]
  have hlog : Real.log ‖originProduct q a t‖ ≤ -L*t^2-(a^2*W)*t*(1-t)*(p-C*t) := by
    nlinarith only [hsum,mul_le_mul_of_nonneg_left hL (sq_nonneg t),
      mul_le_mul_of_nonneg_left hre (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1)) ha)]
  have hpF : 0<‖originProduct q a t‖ := by
    rw [prod,norm_prod]; exact Finset.prod_pos (fun j _ => (sub_pos.mpr ha1).trans_le (hfactor t ht ht1 j))
  have hprod := (Real.log_le_iff_le_exp hpF).mp hlog
  apply hprod.trans_eq
  rw [show a^2*W=(m:ℝ)*a^2*secondMoment q by dsimp only [W];ring]

end Borcea.InnerRadial
