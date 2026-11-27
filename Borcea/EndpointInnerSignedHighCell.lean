import Borcea.EndpointInnerSignedHighPhysics

namespace Borcea.InnerSignedAnnulus.High
open BorceaVariance MeasureTheory Set FiniteCells QuarticEndpoint.I InnerRatioGrid

theorem real_phase_mono {a A s S r t : ℝ} (ha : 0≤a) (hA : a≤A) (hA1 : A<1)
    (hs : 0<S) (hS : S≤s) (hs1 : s≤1) (hr : 0≤r) (ht : 0≤t) :
    max (r*t*(1-(2+A^2/4+A^3/2)*t)+(1/2-A*(1/S-1)/4-A*|t/3-1/4|)*t^2)
      (r*t-t^2/2-A*t^3/3)-A^2/(4*(1-A))*t^4 ≤ phase a s r t := by
  have hA0 := ha.trans hA
  have hsp := hs.trans_le hS
  have hinv := one_div_le_one_div_of_le hs hS
  have hnn : 0≤1/s-1 := sub_nonneg.mpr ((le_div_iff₀ hsp).mpr (by simpa using hs1))
  have hi := mul_le_mul hA (sub_le_sub_right hinv 1) hnn hA0
  have hab := mul_le_mul_of_nonneg_right hA (abs_nonneg (t/3-1/4))
  have htilt : 2+a^2/4+a^3/2≤2+A^2/4+A^3/2 := by
    linarith only [pow_le_pow_left₀ ha hA 2,pow_le_pow_left₀ ha hA 3]
  have hq := div_le_div₀ (sq_nonneg A) (pow_le_pow_left₀ ha hA 2)
    (show 0<4*(1-A) by linarith only [hA1]) (show 4*(1-A)≤4*(1-a) by linarith only [hA])
  unfold phase
  apply sub_le_sub _ (by
    rw [show a^2*t^4/(4*(1-a))=a^2/(4*(1-a))*t^4 by ring]
    exact mul_le_mul_of_nonneg_right hq (pow_nonneg ht 4))
  apply max_le_max
  · nlinarith only [mul_le_mul_of_nonneg_right htilt (mul_nonneg hr (sq_nonneg t)),
      mul_le_mul_of_nonneg_right hi (sq_nonneg t),mul_le_mul_of_nonneg_right hab (sq_nonneg t)]
  · nlinarith only [mul_le_mul_of_nonneg_right hA (pow_nonneg ht 3)]

theorem cell_sound {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) (S L l h : ℚ) {r Y t : ℝ}
    (ha : b.radius.Contains a) (ha1 : (b.radius.hi:ℝ)<1)
    (hr : b.ratio.Contains r) (hY : b.mass.Contains Y) (hYo : 0<(b.mass.lo:ℝ))
    (hr0 : 0<(b.ratio.lo:ℝ)) (hs : 0<(S:ℝ)) (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hYe : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hlog : Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(L:ℝ))
    (hl : 0≤(l:ℝ)) (hT : (⟨l,h⟩:Interval).Contains t) (hh : (h:ℝ)≤1) :
    a^2*directMajorant (reciprocalFamily a ζ) a t ≤ Y*(cell b S L l h:ℝ) := by
  let q := reciprocalFamily a ζ
  let A := (b.radius.hi:ℝ)
  let p := phasePanel (base b S) l h
  let y := (logPhase b L ⟨l,h⟩).lo
  have hp := v.radius_pos
  have ht := hl.trans hT.1
  have ht1 := hT.2.trans hh
  have hYp := hYo.trans_le hY.1
  have hAp := hp.trans_le ha.2
  have hfar (j) : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq (j) : ‖q j‖≤1 := by change ‖((a:ℂ)-ζ j)⁻¹‖≤1;rw [norm_inv];exact inv_le_one_of_one_le₀ (hfar j).le
  have hs1 := (secondMoment_reciprocal_lt_one hm a ζ hfar).le
  have hC := physical_product hm v ζ hζ (ha.2.trans_lt ha1) (hr0.trans_le hr.1) hR hYe ht ht1
  have hP0 : 0≤p := by dsimp [p,phasePanel];exact le_max_left .. 
  have hpre := phase_panel_sound (base b S) hl hT.1 hT.2 hr hr0.le hAp.le (by
    simp only [base,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one]
    positivity [sub_pos.mpr ha1])
  simp only [base,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_one,Rat.cast_ofNat] at hpre
  have hmip := real_phase_mono (t:=t) hp.le ha.2 ha1 hs hS hs1 (hr0.le.trans hr.1) ht
  have hpre' : (p:ℝ)≤max 0 (phase a (secondMoment q) r t) := hpre.trans (max_le_max le_rfl hmip)
  have hex : Real.exp (-Y*max 0 (phase a (secondMoment q) r t))≤(negCap (b.mass.lo*p):ℝ) := by
    have H := mul_le_mul hY.1 hpre' (by exact_mod_cast hP0) hYp.le
    have HH := FockArithmetic.expUp_sound (-(b.mass.lo*p)) (by
      have hp' : 0≤b.mass.lo*p := mul_nonneg (Rat.cast_nonneg.mp hYo.le) hP0
      linarith)
    have hh : 0≤b.mass.lo*p := mul_nonneg (Rat.cast_nonneg.mp hYo.le) hP0
    simp only [negCap,if_pos hh]
    push_cast at HH
    exact (Real.exp_le_exp.mpr (by nlinarith only [H])).trans HH
  have hdA : 0<1-(b.radius.hi:ℝ)*(h:ℝ) := by
    linarith only [ha1,mul_le_of_le_one_right hAp.le hh]
  have hden : 1-(b.radius.hi:ℝ)*(h:ℝ)≤1-a*t :=
    sub_le_sub_left (mul_le_mul ha.2 hT.2 ht hAp.le) 1
  have hE := mul_le_mul (div_le_div_of_nonneg_left hYp.le hdA hden) hex
    (Real.exp_pos _).le (div_nonneg hYp.le hdA.le)
  have hfirst : a^2*directMajorant q a t≤Y*((negCap (b.mass.lo*p):ℝ)/(1-(b.radius.hi:ℝ)*(h:ℝ))) := by
    apply hC.2.trans (hE.trans_eq _);ring
  have hone : a^2*directMajorant q a t≤Y/(1-(b.radius.hi:ℝ)) := by
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hYp.le)
      (le_max_left (0:ℝ) (phase a (secondMoment q) r t)))
    apply hC.2.trans
    apply (mul_le_of_le_one_right (div_nonneg hYp.le (hdA.le.trans hden)) h).trans
    exact div_le_div_of_nonneg_left hYp.le (sub_pos.mpr ha1)
      (sub_le_sub_left ((mul_le_of_le_one_right hp.le ht1).trans ha.2) 1)
  unfold cell
  rw [Rat.cast_min,mul_min_of_nonneg _ _ hYp.le]
  apply le_min
  · simpa only [p,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_one] using hfirst
  · by_cases hpos : 0≤y
    · let c := (curvature b:ℝ)
      have dc : 0<1-(b.radius.hi:ℝ) := sub_pos.mpr ha1
      have c0 : 0≤c := by dsimp [c,curvature];push_cast;positivity
      have csum : c*(3*(1-(b.radius.hi:ℝ))^2)=b.radius.hi := by dsimp [c,curvature];push_cast;field_simp
      have cphy : a≤c*(3*(1-a)^2) := by
        nlinarith only [csum,ha.2,mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dc.le (sub_le_sub_left ha.2 1) 2) c0]
      let E := (L:ℝ)*t^2+Y*t*(1-t)*(r-c*t)
      have hmem : (logPhase b L ⟨l,h⟩).Contains E := by
        exact add_mem (mul_mem (pt_mem _) (sq_mem hT)) (mul_mem (mul_mem (mul_mem hY hT)
          (sub_mem (by simpa using pt_mem 1) hT)) (sub_mem hr (mul_mem (pt_mem _) hT)))
      have hi := direct_majorant_log_interpolation hm q hq hp.le (ha.2.trans_lt ha1) ht ht1 cphy c0 hlog hR.ge
      dsimp only at hi
      rw [show (m:ℝ)*a^2*secondMoment q=Y by rw [hYe];ring] at hi
      have ee : Real.exp (-E)≤(negCap y:ℝ) := by
        rw [negCap,if_pos hpos]
        exact (Real.exp_le_exp.mpr (neg_le_neg hmem.1)).trans (by
          simpa using FockArithmetic.expUp_sound (-y) (by linarith))
      have HH := mul_le_mul (div_le_div_of_nonneg_left hYp.le dc (sub_le_sub_left ha.2 1))
        ee (Real.exp_pos _).le (div_nonneg hYp.le dc.le)
      have hx : a^2*directMajorant q a t≤Y*((negCap y:ℝ)/(1-(b.radius.hi:ℝ))) := by
        rw [show -((L:ℝ))*t^2-Y*t*(1-t)*(r-c*t) = -E by dsimp only [E];ring] at hi
        apply hi.trans (HH.trans_eq _);ring
      simpa only [y,if_pos hpos,Rat.cast_div,Rat.cast_sub,Rat.cast_one] using hx
    · rw [if_neg hpos]
      push_cast
      apply hone.trans
      rw [show Y/(1-(b.radius.hi:ℝ))=Y*(1/(1-(b.radius.hi:ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤3)
        (sub_nonneg.mpr ha1.le)) hYp.le

end Borcea.InnerSignedAnnulus.High
