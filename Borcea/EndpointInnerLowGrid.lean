import Borcea.EndpointInnerLowProduct
import Borcea.EndpointInnerLowDeletion
import Borcea.EndpointInnerLowMassCap

namespace Borcea.InnerRadial
open BorceaVariance FiniteCells QuarticEndpoint.I InnerRatioGrid InnerSignedAnnulus

theorem coeff_sound (b : Row) {a r s t : ℝ} {S h : ℚ}
    (ha : b.radius.Contains a) (ha0 : 0≤a) (ha1 : (b.radius.hi:ℝ)<1)
    (hr : b.ratio.Contains r) (hr0 : 0≤r) (hs : 0<(S:ℝ)) (hs' : (S:ℝ)≤s) (hs1 : s≤1)
    (ht : 0≤t) (hT : t≤(h:ℝ)) (hh : (h:ℝ)≤1) :
    0≤(coeff b S h:ℝ) ∧
    1+(a*t)*(r*a+1/s-1)+(a*t)^2/(1-a*t) ≤ (coeff b S h:ℝ) := by
  have a0 := ha0.trans ha.2
  have up : a*t≤(b.radius.hi:ℝ)*(h:ℝ) := mul_le_mul ha.2 hT ht a0
  have u0 := mul_nonneg ha0 ht
  have d0 : 0<1-(b.radius.hi:ℝ)*(h:ℝ) :=
    sub_pos.mpr ((mul_le_of_le_one_right a0 hh).trans_lt ha1)
  have small : 1≤1/s := (le_div_iff₀ (hs.trans_le hs')).mpr (by simpa using hs1)
  have rho : r*a+1/s-1≤(b.ratio.hi:ℝ)*(b.radius.hi:ℝ)+1/(S:ℝ)-1 := by
    linarith only [mul_le_mul hr.2 ha.2 ha0 (hr0.trans hr.2),one_div_le_one_div_of_le hs hs']
  have nn : 0≤r*a+1/s-1 := by linarith only [mul_nonneg hr0 ha0,small]
  have linear := mul_le_mul up rho nn (u0.trans up)
  have quad := div_le_div₀ (sq_nonneg ((b.radius.hi:ℝ)*h)) (pow_le_pow_left₀ u0 up 2)
    d0 (sub_le_sub_left up 1)
  unfold coeff
  push_cast
  have H := add_le_add (add_le_add (le_refl (1:ℝ)) linear) quad
  exact ⟨(by positivity [nn,u0,(d0.trans_le (sub_le_sub_left up 1)).le] :
    0≤1+(a*t)*(r*a+1/s-1)+(a*t)^2/(1-a*t)).trans H,H⟩

theorem mass_cell_sound {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) (S L l h : ℚ) {r Y t : ℝ}
    (ha : b.radius.Contains a) (ha1 : (b.radius.hi:ℝ)<1)
    (hr : b.ratio.Contains r) (hY : b.mass.Contains Y) (hy0 : 0<(b.mass.lo:ℝ))
    (hr0 : 0<(b.ratio.lo:ℝ)) (hs : 0<(S:ℝ)) (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hYe : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hlog : Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(L:ℝ)) (hL : 0≤(L:ℝ))
    (hl : 0≤(l:ℝ)) (hT : (⟨l,h⟩:Interval).Contains t) (hh : (h:ℝ)≤1) :
    a^2*directMajorant (reciprocalFamily a ζ) a t ≤ (massCell b S L l h:ℝ) := by
  let q := reciprocalFamily a ζ
  let p := phasePanel (High.base b S) l h
  let x := logRate b l h
  let P := ‖originProduct q a t‖
  have ht := hl.trans hT.1
  have ht1 := hT.2.trans hh
  have hYp := hy0.trans_le hY.1
  have hAp := v.radius_pos.trans_le ha.2
  have hfar (j) : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq (j) : ‖q j‖≤1 := by change ‖((a:ℂ)-ζ j)⁻¹‖≤1;rw [norm_inv];exact inv_le_one_of_one_le₀ (hfar j).le
  have hs1 := (secondMoment_reciprocal_lt_one hm a ζ hfar).le
  have prod := signed_product_bound hm v ζ hζ (ha.2.trans_lt ha1) (hr0.trans_le hr.1) hR hYe ht ht1
  have p0 : 0≤p := by dsimp [p,phasePanel];exact le_max_left ..
  have hpre := phase_panel_sound (High.base b S) hl hT.1 hT.2 hr hr0.le hAp.le (by
    simp only [High.base,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one]
    positivity [sub_pos.mpr ha1])
  simp only [High.base,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] at hpre
  have hmip := High.real_phase_mono (t:=t) v.radius_pos.le ha.2 ha1 hs hS hs1 (hr0.le.trans hr.1) ht
  have pr : (p:ℝ)≤max 0 (phase a (secondMoment q) r t) := hpre.trans (max_le_max le_rfl hmip)
  have first : Y*P ≤ (massCap b.mass p:ℝ) := by
    have yh : 0≤b.mass.hi := Rat.cast_nonneg.mp (hYp.le.trans hY.2)
    have guard : -b.mass.hi*p<1024 := by linarith only [mul_nonneg yh p0]
    have bound : P ≤ Real.exp (-Y*(p:ℝ)) := prod.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left pr (neg_nonpos.mpr hYp.le)))
    exact (mul_le_mul_of_nonneg_left bound hYp.le).trans (massCap_sound _ _ hY hy0.le guard)
  have cf := coeff_sound b ha v.radius_pos.le ha1 hr (hr0.le.trans hr.1) hs hS hs1 ht hT.2 hh
  have u0 := mul_nonneg v.radius_pos.le ht
  have u1 := (mul_le_of_le_one_right v.radius_pos.le ht1).trans_lt (ha.2.trans_lt ha1)
  have de := weighted_resolvent hm q hq v.radius_pos.le u0 u1 (hs.trans_le hS) hR
  have eq1 : directMajorant q (a*t) 1=directMajorant q a t := by simp [directMajorant,Complex.ofReal_mul]
  have eq2 : originProduct q (a*t) 1=originProduct q a t := by simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
  rw [eq1,eq2] at de
  have weighted : a^2*directMajorant q a t ≤ (Y*P)*(coeff b S h:ℝ) := by
    have calc₁ := mul_le_mul_of_nonneg_left de (sq_nonneg a)
    have calc₂ := mul_le_mul_of_nonneg_left cf.2 (mul_nonneg hYp.le (norm_nonneg _ : 0≤P))
    rw [hYe] at calc₂ ⊢
    nlinarith only [calc₁,calc₂]
  change a^2*directMajorant q a t ≤
    (((if -b.mass.hi*x<1024 then min (massCap b.mass p) (FockArithmetic.expUp (-L*l^2)*massCap b.mass x)
      else massCap b.mass p)*coeff b S h:ℚ):ℝ)
  split_ifs with guard
  · have second : Y*P ≤ (FockArithmetic.expUp (-L*l^2):ℝ)*(massCap b.mass x:ℝ) := by
      let c := (curvature b:ℝ)
      have dc := sub_pos.mpr ha1
      have c0 : 0≤c := by dsimp [c,curvature];push_cast;positivity
      have csum : c*(3*(1-(b.radius.hi:ℝ))^2)=b.radius.hi := by dsimp [c,curvature];push_cast;field_simp
      have cphy : a≤c*(3*(1-a)^2) := by
        nlinarith only [csum,ha.2,mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dc.le (sub_le_sub_left ha.2 1) 2) c0]
      have xm : (x:ℝ)≤t*(1-t)*(r-c*t) :=
        (mul_mem (mul_mem hT (sub_mem (by simpa using pt_mem 1) hT))
          (sub_mem hr (mul_mem (pt_mem _) hT))).1
      have inter := interpolated_product_bound hm q hq v.radius_pos.le (ha.2.trans_lt ha1) ht ht1 cphy c0 hlog hR.ge
      dsimp only at inter
      rw [show (m:ℝ)*a^2*secondMoment q=Y by rw [hYe];ring] at inter
      have e : P ≤ Real.exp (-(L:ℝ)*(l:ℝ)^2)*Real.exp (-Y*(x:ℝ)) := by
        rw [←Real.exp_add]
        have e₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hT.1 2) hL
        have e₂ := mul_le_mul_of_nonneg_left xm hYp.le
        exact inter.trans (Real.exp_le_exp.mpr (by nlinarith only [e₁,e₂]))
      have es := FockArithmetic.expUp_sound (-L*l^2) (by
        have nn := mul_nonneg (Rat.cast_nonneg.mp hL) (sq_nonneg l);linarith)
      push_cast at es
      have mc := massCap_sound b.mass x hY hy0.le guard
      exact (mul_le_mul_of_nonneg_left e hYp.le).trans (by
        have ee := mul_le_mul es mc (mul_nonneg hYp.le (Real.exp_pos _).le) ((Real.exp_pos _).le.trans es)
        nlinarith only [ee])
    push_cast
    exact weighted.trans (mul_le_mul_of_nonneg_right (le_min first second) cf.1)
  · push_cast
    exact weighted.trans (mul_le_mul_of_nonneg_right first cf.1)

end Borcea.InnerRadial
