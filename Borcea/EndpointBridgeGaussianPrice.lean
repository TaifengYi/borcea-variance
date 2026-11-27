import Borcea.EndpointBridgeHalfDecay
import Borcea.EndpointBridgeLogPanels
import Borcea.EndpointCompactRatioMid150
import Borcea.EndpointSmallMassSound

namespace Borcea.CompactGaussian
open BorceaVariance MeasureTheory Set

def neg (x : ℚ) := (SmallMassGrid.negExp (x/4))^4
theorem neg_sound (x : ℚ) (hx : 0≤x) : Real.exp (-(x:ℝ))≤(neg x:ℝ) := by
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le (SmallMassGrid.negExp_sound (x/4) (by positivity)) 4
  rw [←Real.exp_nat_mul] at hh
  simp only [neg,Rat.cast_pow]
  apply (le_of_eq _).trans hh
  congr 1; push_cast; ring

def gap (k B : ℚ) := (1-B)*k^2/(2*(1-k))
def divisor (K B U : ℚ) := K*B/(B-2*U)
def price (M F Z S k U B K : ℚ) :=
  let D := divisor K B U
  4/(M*(k*F)^2)+2/(k^2*S)*neg ((M-1)*gap k B*Z)+3*D/2*neg (M*Z*B^2/D)+1/25

private theorem gaussian_tail {W b a D : ℝ} (hD : 0<D) :
    (∫u in b..a,u*(W*3*Real.exp (-u^2*W/D))) ≤ (3*D/2)*Real.exp (-b^2*W/D) := by
  let F (t : ℝ) := -(3*D/2)*Real.exp (-t^2*W/D)
  have dF (t : ℝ) : HasDerivAt F (t*(W*3*Real.exp (-t^2*W/D))) t := by
    have h := (((((hasDerivAt_id t).pow 2).neg.mul_const W).div_const D).exp).const_mul (-(3*D/2))
    convert h using 1 <;> first | rfl | (dsimp [F]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t)
    ((by fun_prop : Continuous (fun t : ℝ => t*(W*3*Real.exp (-t^2*W/D)))).intervalIntegrable _ _)]
  dsimp only [F]
  linarith only [mul_nonneg (by linarith only [hD] : 0≤3*D/2) (Real.exp_pos (-a^2*W/D)).le]

theorem integral_le_price {m : ℕ} (hm : 2≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/5≤a) (ha6 : a≤6)
    (M F Z S k U B K : ℚ) (hM : 1<(M:ℝ)) (hmM : (M:ℝ)≤m)
    (hF0 : 0<(F:ℝ)) (hF : (F:ℝ)≤a*secondMoment (reciprocalFamily a ζ))
    (hZ : 0≤(Z:ℝ)) (hZl : (Z:ℝ)≤a^2*secondMoment (reciprocalFamily a ζ))
    (hS : 0<(S:ℝ)) (hSl : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hk : 0<(k:ℝ)) (hk1 : (k:ℝ)≤1/4) (hb0 : 0<(B:ℝ)) (hb1 : (B:ℝ)<1)
    (hkb : (k:ℝ)≤B) (hcell : ((k:ℝ)≤1/5 ∧ (B:ℝ)≤4/5) ∨ a≤1)
    (hU : 0≤(U:ℝ)) (hgap : 2*(U:ℝ)<B) (hK : K=14 ∨ (K=5 ∧ a≤1/2))
    (hlo : (k:ℝ)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(U:ℝ)*a*secondMoment (reciprocalFamily a ζ))
    : a^2*(∫t in (0:ℝ)..1,t*directMajorant (reciprocalFamily a ζ) a t) ≤ (price M F Z S k U B K:ℝ)-1/25 := by
  let G := (gap k B:ℝ)
  let D := (divisor K B U:ℝ)
  have hK0 : 0<(K:ℝ) := by rcases hK with h | ⟨h,_⟩ <;> rw [h] <;> norm_num
  have hD : 0<D := by dsimp [D,divisor];push_cast; exact div_pos (mul_pos hK0 hb0) (sub_pos.mpr hgap)
  have hDgap : 2*D*(U:ℝ)=(D-(K:ℝ))*B := by
    dsimp [D,divisor]; push_cast; field_simp [(sub_pos.mpr hgap).ne']; ring
  have hDlo : (K:ℝ)≤D := by
    dsimp [D,divisor];push_cast;rw [le_div_iff₀ (sub_pos.mpr hgap)]
    nlinarith only [mul_nonneg hK0.le hU]
  have hG0 : 0≤G := by dsimp [G,gap];push_cast; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hb1.le) (sq_nonneg _)) (by linarith only [hk1])
  have hGC : 2*G*(1-(k:ℝ))=(1-(B:ℝ))*(k:ℝ)^2 := by
    dsimp [G,gap];push_cast;field_simp [show 1-(k:ℝ)≠0 by linarith only [hk1]]
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let d := (k:ℝ)*a*s
  let r := (k:ℝ)*a
  let b := (B:ℝ)*a
  let W := (m:ℝ)*s
  let Y := a^2*W
  change (F:ℝ)≤a*s at hF
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hW : ∑j,‖q j‖^2=W := sum_sq_eq_card_mul_secondMoment hm0 q
  have hw : 0≤W := mul_nonneg hmp.le hs.le
  have hr : 0<r := by dsimp [r]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hBp : 0<(B:ℝ) := by linarith
  have hb : 0<b := by dsimp [b]; positivity
  have hba : b≤a := mul_le_of_le_one_left hp.le (by linarith)
  have hY : (M:ℝ)*Z≤Y := by
    dsimp only [Y,W]; nlinarith only [mul_le_mul hmM hZl hZ hmp.le]
  have hfirst : 4/((m:ℝ)*d^2)≤4/((M:ℝ)*((k:ℝ)*F)^2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul hmM (pow_le_pow_left₀ (by positivity) (by dsimp only [d]; nlinarith only [mul_le_mul_of_nonneg_left hF hk.le]) 2) (sq_nonneg _) hmp.le
  have hEnd : factorMean q a 1≤1 := by simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
    (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hrs : r*s=d := rfl
  have hAs2 : a*s≤2 := by
    have he := v.segment_factor_budget hm0 ζ hζ hp.le le_rfl
    have hj (j : Fin m) : a*‖q j‖^2≤1+‖1-(a:ℂ)*q j‖ := by
      have htri := norm_sub_le (1:ℂ) (1-(a:ℂ)*q j)
      rw [sub_sub_cancel,norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at htri
      exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left (hq j) (norm_nonneg (q j))] : ‖q j‖^2≤‖q j‖) hp.le).trans htri
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,hW] at ht
    change ∑ j, ‖1-(a:ℂ)*q j‖≤(m:ℝ) at he
    apply (mul_le_mul_iff_right₀ hmp).mp
    dsimp only [W] at ht; nlinarith only [ht,he]
  have hrd : r*d≤1 := by
    have hh : r≤3/2 := (mul_le_mul hk1 ha6 hp.le (by norm_num)).trans_eq (by ring)
    have hh' : d≤1/2 := by dsimp only [d]; nlinarith only [mul_le_mul hk1 hAs2 (mul_nonneg hp.le hs.le) (by norm_num)]
    nlinarith only [mul_le_mul hh hh' hd.le (by norm_num)]
  have hbd : b*d/2≤1 := by
    have hh' : d≤1/2 := by dsimp only [d]; nlinarith only [mul_le_mul hk1 hAs2 (mul_nonneg hp.le hs.le) (by norm_num)]
    rcases hcell with ⟨hk2,hB2⟩ | hlow
    · have hh : b≤24/5 := (mul_le_mul hB2 ha6 hp.le (by norm_num)).trans_eq (by ring)
      have hh' : d≤2/5 := by dsimp only [d]; nlinarith only [mul_le_mul hk2 hAs2 (mul_nonneg hp.le hs.le) (by norm_num)]
      nlinarith only [mul_le_mul hh hh' hd.le (by norm_num)]
    · nlinarith only [mul_le_mul (hba.trans hlow) hh' hd.le (by norm_num)]
  have hrl : r≤a/4 := by dsimp only [r]; linarith only [mul_le_mul_of_nonneg_right hk1 hp.le]
  have hbr : r≤b := mul_le_mul_of_nonneg_right hkb hp.le
  have hi := compact_sloped_integral_general (by omega : 2≤m) q hq hp hb hba hd hr hs hrs rfl
    (by linarith) (by linarith) hrd (A:=a-r) le_rfl (by linarith) hbd hlo hEnd
  let g := G*a^2*s
  have hG : (a-b)*r*d/(2*(a-r))=g := by
    rw [div_eq_iff (by linarith : 2*(a-r)≠0)]
    dsimp only [r,d,b,g]
    linear_combination -(a^3*s)*hGC
  have hA : 2*a*(a-r)*s/d^2≤2/(k^2*s) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) (by positivity)]
    dsimp only [d,r]; nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hk.le 3) (sq_nonneg a)) (sq_nonneg s)]
  dsimp only at hi
  rw [hG,compact_rescale_majorant] at hi
  have hGp : 0≤G := hG0
  have hg : 0≤g := by dsimp only [g]; positivity
  have hkpos : 0≤1-g := by
    have h := compact_moment_chord_general hm0 q hd hr hrd hrs.le (sub_nonneg.mpr hba)
      (by rw [sub_sub_cancel]; linarith) (by linarith) (A:=a-r) le_rfl hlo hEnd
    rw [sub_sub_cancel,hG] at h
    exact (factorMean_nonneg q b 1).trans h.2
  have hmr : (M:ℝ)-1≤((m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
    exact sub_le_sub_right hmM 1
  have hT : Real.exp (-((m-1:ℕ):ℝ)*g)≤(neg ((M-1)*gap k B*Z):ℝ) := by
    apply (Real.exp_le_exp.mpr _).trans (neg_sound _ (by
      apply (Rat.cast_nonneg (K:=ℝ)).mp;push_cast;change 0≤((M:ℝ)-1)*G*Z; positivity [sub_nonneg.mpr hM.le]))
    push_cast
    change -((m-1:ℕ):ℝ)*g≤-(((M:ℝ)-1)*G*Z)
    dsimp only [g]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hmr hZl hZ (Nat.cast_nonneg (α:=ℝ) (m-1))) hG0]
  have hpow : (1-g)^(m-1)≤(neg ((M-1)*gap k B*Z):ℝ) := by
    have h := pow_le_pow_left₀ hkpos (show 1-g≤Real.exp (-g) by linarith only [Real.add_one_le_exp (-g)]) (m-1)
    rw [←Real.exp_nat_mul,mul_neg] at h
    exact h.trans (by simpa only [neg_mul] using hT)
  have hterm := mul_le_mul (hA.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hSl (sq_nonneg (k:ℝ))))) hpow (pow_nonneg hkpos _) (by positivity : 0≤2/((k:ℝ)^2*S))
  have hR : (∑j,(q j).re)≤(U:ℝ)*a*W := by
    change (∑j,(q j).re)/(m:ℝ)≤(U:ℝ)*a*s at hhi
    rw [div_le_iff₀ hmp] at hhi
    dsimp only [W]; linarith only [hhi]
  have hdec (u : ℝ) (hbu : b≤u) : (K:ℝ)*u^2*W≤D*(u^2*W-2*u*(∑j,(q j).re)) := by
    have hu : 0≤u := hb.le.trans hbu
    change (B:ℝ)*a≤u at hbu
    have h1 := mul_le_mul_of_nonneg_right hDgap.le (mul_nonneg (mul_nonneg hp.le hu) hw)
    have h2 := mul_le_mul_of_nonneg_right hbu (mul_nonneg (sub_nonneg.mpr hDlo) (mul_nonneg hu hw))
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hR (mul_nonneg hD.le hu)]
  have ht (u : ℝ) (hu : u∈Icc b a) : u*directMajorant q u 1≤u*(W*3*Real.exp (-u^2*W/D)) := by
    have hu0 := hb.le.trans hu.1
    have he' : directMajorant q u 1≤W*3*Real.exp (-(u^2*W-2*u*∑j,(q j).re)/(K:ℝ)) := by
      rcases hK with h | ⟨h,hsmall⟩
      · rw [h]; simp only [Rat.cast_ofNat]
        simpa only [hW] using compact_deleted_decay q hq hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
      · rw [h]; simp only [Rat.cast_ofNat]
        simpa only [hW] using compact_half_deleted_decay q hq hu0 (hu.2.trans hsmall) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
    exact mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ hK0 hD]; nlinarith only [hdec u hu.1])) (by positivity))) hu0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have htail := (intervalIntegral.integral_mono_on (μ:=volume) hba (hc.intervalIntegrable b a)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/D)))).intervalIntegrable _ _) ht).trans (gaussian_tail hD)
  have hE : Real.exp (-b^2*W/D)≤(neg (M*Z*B^2/divisor K B U):ℝ) := by
    apply (Real.exp_le_exp.mpr _).trans (neg_sound _ (by
      apply (Rat.cast_nonneg (K:=ℝ)).mp;push_cast;change 0≤(M:ℝ)*Z*(B:ℝ)^2/D;positivity))
    push_cast
    change -b^2*W/D≤-((M:ℝ)*Z*(B:ℝ)^2/D)
    rw [neg_mul,neg_div,neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ hD.le
    dsimp only [b,Y] at *
    nlinarith only [mul_le_mul_of_nonneg_right hY (sq_nonneg (B:ℝ))]
  have htail' := htail.trans (mul_le_mul_of_nonneg_left hE (by positivity : 0≤3*D/2))
  rw [compact_rescale_majorant,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)]
  simp only [price,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
  change _≤4/((M:ℝ)*((k:ℝ)*F)^2)+2/((k:ℝ)^2*S)*(neg ((M-1)*gap k B*Z):ℝ)+3*D/2*(neg (M*Z*B^2/divisor K B U):ℝ)+1/25-1/25
  linarith only [hfirst,hterm,hi,htail']

theorem exclude_with_radial {m : ℕ} (hm : 10000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/5≤a) (ha6 : a≤6)
    (M F Z S k U B K : ℚ) (hM : 1<(M:ℝ)) (hmM : (M:ℝ)≤m)
    (hF0 : 0<(F:ℝ)) (hF : (F:ℝ)≤a*secondMoment (reciprocalFamily a ζ))
    (hZ : 0≤(Z:ℝ)) (hZl : (Z:ℝ)≤a^2*secondMoment (reciprocalFamily a ζ))
    (hS : 0<(S:ℝ)) (hSl : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hk : 0<(k:ℝ)) (hk1 : (k:ℝ)≤1/4) (hb0 : 0<(B:ℝ)) (hb1 : (B:ℝ)<1)
    (hkb : (k:ℝ)≤B) (hcell : ((k:ℝ)≤1/5 ∧ (B:ℝ)≤4/5) ∨ a≤1)
    (hU : 0≤(U:ℝ)) (hgap : 2*(U:ℝ)<B) (hK : K=14 ∨ (K=5 ∧ a≤1/2))
    (hlo : (k:ℝ)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(U:ℝ)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4≤(∑j,|‖z j‖-1|)/((m:ℝ)+1))
    (hsize : 16≤((m:ℝ)+1)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hprice : price M F Z S k U B K<1) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hp := v.radius_pos
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hm0 : 0<m := by omega
  have hmR : (10000:ℝ)≤m := by exact_mod_cast hm
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have estimate := integral_le_price (by omega : 2≤m) v ζ hζ ha ha6 M F Z S k U B K hM hmM
    hF0 hF hZ hZl hS hSl hk hk1 hb0 hb1 hkb hcell hU hgap hK hlo hhi
  let ω := (∑ j, |‖z j‖-1|)/((m:ℝ)+1)
  have hω : a*s/4≤ω := hdev
  have harg : -((m:ℝ)+1)*ω^2/2≤ -8 := by
    change 16≤((m:ℝ)+1)*(a*s/4)^2 at hsize
    nlinarith only [hsize,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hω 2)
      (by positivity : 0≤(m:ℝ)+1)]
  have hrad := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖) (fun _ => norm_nonneg _) v.total
  push_cast at hrad
  change (∏ j, ‖z j‖)^2 ≤ Real.exp (-((m:ℝ)+1)*ω^2/2) at hrad
  have hh := hrad.trans (Real.exp_le_exp.mpr harg)
  rw [Real.exp_neg,←one_div] at hh
  have hm' := hh.trans (one_div_le_one_div_of_le (by norm_num : 0<(2500:ℝ))
    (le_trans (by norm_num) (exp_lower_quadratic_after_nat 8 (by norm_num : (8:ℝ)≤8))))
  have hM' : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖≤1/50 := by
    have h := (sq_le_sq₀ (Finset.prod_nonneg (s:=Finset.univ) fun j _ => norm_nonneg (z j)) (by norm_num : 0≤(1/50:ℝ))).mp (by linarith only [hm'])
    simpa only [sub_self,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod,
      Complex.ofReal_zero,zero_sub,norm_neg] using h
  have hP : ‖originProduct q a 1‖≤1/50 := by
    have h := v.median_derivative_product_cap (by omega) ζ hζ
    have hr : 100≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
    have hD0 : 1≤∏j,‖(a:ℂ)-ζ j‖ := Finset.one_le_prod fun j _=>(hfar j).le
    change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*(∏j,‖(a:ℂ)-ζ j‖))≤33/20 at h
    nlinarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul hr hD0 zero_le_one (Real.sqrt_nonneg _)) (norm_nonneg (originProduct q a 1))]
  have hyp := v.shifted_primitive_exact hm0 ζ hζ hp.le hM'
  change 1≤‖originProduct q a 1‖+1/50+a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at hyp
  have hpR := (Rat.cast_lt (K:=ℝ)).mpr hprice
  simp only [Rat.cast_one] at hpR
  linarith only [hyp,hP,estimate,hpR]

theorem exclude {m : ℕ} (hm : 15000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/5≤a) (ha6 : a≤6)
    (M F Z S k U B K : ℚ) (hM : 1<(M:ℝ)) (hmM : (M:ℝ)≤m)
    (hF0 : 0<(F:ℝ)) (hF : (F:ℝ)≤a*secondMoment (reciprocalFamily a ζ))
    (hZ : 0≤(Z:ℝ)) (hZl : (Z:ℝ)≤a^2*secondMoment (reciprocalFamily a ζ))
    (hS : 0<(S:ℝ)) (hSl : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hk : 0<(k:ℝ)) (hk1 : (k:ℝ)≤1/4) (hb0 : 0<(B:ℝ)) (hb1 : (B:ℝ)<1)
    (hkb : (k:ℝ)≤B) (hcell : ((k:ℝ)≤1/5 ∧ (B:ℝ)≤4/5) ∨ a≤1)
    (hU : 0≤(U:ℝ)) (hgap : 2*(U:ℝ)<B) (hK : K=14 ∨ (K=5 ∧ a≤1/2))
    (hlo : (k:ℝ)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(U:ℝ)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4≤(∑j,|‖z j‖-1|)/((m:ℝ)+1))
    (hprice : price M F Z S k U B K<1) : False := by
  have hh := (v.compact_outer_mass_floor (by omega) ha ha6 ζ hζ).1
  have hmR : (15000:ℝ)≤m := by exact_mod_cast hm
  have hsize : 16≤((m:ℝ)+1)*(a*secondMoment (reciprocalFamily a ζ)/4)^2 := by
    have h := mul_le_mul (show (15000:ℝ)≤(m:ℝ)+1 by linarith only [hmR])
      (pow_le_pow_left₀ (by norm_num : 0≤(1/28:ℝ)) (show 1/28≤a*secondMoment (reciprocalFamily a ζ)/4 by linarith only [hh]) 2)
      (by norm_num) (by positivity)
    nlinarith only [h]
  exact exclude_with_radial (by omega) v ζ hζ ha ha6 M F Z S k U B K hM hmM hF0 hF hZ hZl hS hSl hk hk1 hb0 hb1 hkb hcell hU hgap hK hlo hhi hdev hsize hprice

end Borcea.CompactGaussian
