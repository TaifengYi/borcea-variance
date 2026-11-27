import Borcea.ExteriorGaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Borcea
open Set MeasureTheory Filter
open scoped Topology

/-- Three integrations by parts on a half-line control the large linear
parameter in the complex half-Gaussian, uniformly in its quadratic coefficient. -/
theorem endpoint_wide_gaussian_large_estimate (L c : ℂ) (hL : 0 ≤ L.re)
    (hc : (54/100:ℝ) ≤ c.re) (hn : ‖c‖ ≤ 1) :
    ‖L‖^2-14 ≤ ‖L‖^3*‖∫t : ℝ in Ioi 0,
      Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let g (k : ℕ) (t : ℝ) := t^k*Real.exp (-(27/100)*t^2)
  let J (t : ℝ) := (3*c^2*(t:ℂ)-c^3*(t:ℂ)^3)*F t
  let V (t : ℝ) := (L^2-L*c*(t:ℂ)+c^2*(t:ℂ)^2-c)*F t
  have hF (t : ℝ) (ht : 0 ≤ t) : ‖F t‖ ≤ Real.exp (-(27/100)*t^2) := by
    dsimp only [F]
    rw [Complex.norm_exp,Real.exp_le_exp,← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg ht hL,mul_le_mul_of_nonneg_left hc (sq_nonneg t),sq_nonneg t]
  have hder (t : ℝ) : HasDerivAt V (-(L^3)*F t+J t) t := by
    have hT := (hasDerivAt_id t).ofReal_comp
    have h₂ := (((hasDerivAt_id t).pow 2).div_const 2).ofReal_comp
    have dF : HasDerivAt F ((-L-(t:ℂ)*c)*F t) t := by
      convert ((hT.neg.mul_const L).sub (h₂.mul_const c)).cexp using 1 <;>
        first | rfl | (dsimp [F]; push_cast; ring)
    have hpoly := ((((hT.const_mul (L*c)).const_sub (L^2)).add
      ((hT.fun_pow 2).const_mul (c^2))).sub_const c)
    convert hpoly.mul dF using 1 <;> first | rfl | (dsimp [V,J]; ring)
  have hg (k : ℕ) : IntegrableOn (g k) (Ioi 0) := by
    simpa only [g,Real.rpow_natCast,Real.rpow_two] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=(k:ℝ))
        (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) (by norm_num : (0:ℝ)<27/100))
  have hcontF : Continuous F := by dsimp [F]; fun_prop
  have hIF : IntegrableOn F (Ioi 0) := by
    apply (hg 0).mono' hcontF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    simpa [g] using hF t ht.le
  have hJn (t : ℝ) (ht : 0 ≤ t) : ‖J t‖ ≤ 3*g 1 t+g 3 t := by
    have h2 : ‖c‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg c) hn 2
    have h3 : ‖c‖^3 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg c) hn 3
    change ‖(3*c^2*(t:ℂ)-c^3*(t:ℂ)^3)*F t‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul (norm_sub_le _ _) (hF t ht) (norm_nonneg _) (by positivity)).trans
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht,Complex.norm_ofNat,g,pow_one]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht)
      (Real.exp_pos (-(27/100)*t^2)).le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (pow_nonneg ht 3))
      (Real.exp_pos (-(27/100)*t^2)).le]
  have hg13 : IntegrableOn (fun t => 3*g 1 t+g 3 t) (Ioi 0) :=
    ((hg 1).const_mul _).add (hg 3)
  have hIJ : IntegrableOn J (Ioi 0) := by
    apply hg13.mono' (show Continuous J by dsimp [J,F]; fun_prop).aestronglyMeasurable
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hJn t ht.le)
  have hlim (k : ℕ) : Tendsto (fun t : ℝ => (t:ℂ)^k*F t) atTop (𝓝 0) := by
    have hdec : Tendsto (fun t : ℝ => t^k*Real.exp (-(27/100)*t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (27/100) (by norm_num)
    apply squeeze_zero_norm' _ hdec
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤t)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) k)
    exact (hF t (by linarith)).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0≤t)]))
  have hVlim : Tendsto V atTop (𝓝 0) := by
    have h := ((((hlim 0).const_mul (L^2)).sub ((hlim 1).const_mul (L*c))).add
      ((hlim 2).const_mul (c^2))).sub ((hlim 0).const_mul c)
    simp only [mul_zero,sub_zero,add_zero,pow_zero,one_mul,pow_one] at h
    exact h.congr (fun t => by dsimp [V]; ring)
  have hid := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t ∈ Ici (0:ℝ)) => hder t)
    ((hIF.const_mul (-(L^3))).add hIJ) hVlim
  rw [integral_add (hIF.const_mul _) hIJ,integral_const_mul] at hid
  have hV0 : V 0 = L^2-c := by simp [V,F]
  rw [hV0,zero_sub] at hid
  have hJ := MeasureTheory.norm_integral_le_of_norm_le hg13
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hJn t ht.le))
  have hm (k : ℕ) : (∫ t in Ioi (0:ℝ),g k t) =
      (27/100:ℝ)^(-((k:ℝ)+1)/2)*(1/2)*Real.Gamma (((k:ℝ)+1)/2) := by
    simpa only [g,Real.rpow_natCast,Real.rpow_two] using
      (integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(k:ℝ)) (by norm_num)
        (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num : (0:ℝ)<27/100))
  rw [integral_add ((hg 1).const_mul _) (hg 3),integral_const_mul,hm,hm] at hJ
  norm_num [Real.rpow_neg_one,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 27/100)] at hJ
  have he : L^2 = L^3*(∫ t in Ioi (0:ℝ),F t)+c-(∫ t in Ioi (0:ℝ),J t) := by
    linear_combination hid
  have hb := calc
    ‖L^2‖ = ‖L^3*(∫ t in Ioi (0:ℝ),F t)+c-(∫ t in Ioi (0:ℝ),J t)‖ := congrArg norm he
    _ ≤ ‖L^3*(∫ t in Ioi (0:ℝ),F t)‖+‖c‖+‖∫ t in Ioi (0:ℝ),J t‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  simp only [norm_mul,norm_pow] at hb
  change ‖L‖^2-14 ≤ ‖L‖^3*‖∫t : ℝ in Ioi 0,F t‖
  linarith only [hb,hn,hJ]

theorem endpoint_wide_gaussian_large_parameter (L c : ℂ) (hL : 0 ≤ L.re)
    (hc : (54/100:ℝ) ≤ c.re) (hn : ‖c‖ ≤ 1) (hlarge : 8 ≤ ‖L‖) :
    (85/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
      Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let R := ‖L‖
  let D := ‖∫ t in Ioi (0:ℝ),F t‖
  change 85/100 ≤ (1+R)*D
  have hr : 8 ≤ R := hlarge
  have hmR : R^2-14 ≤ R^3*D := endpoint_wide_gaussian_large_estimate L c hL hc hn
  by_contra! h
  have hupper := mul_lt_mul_of_pos_left h (show 0<R^3 by positivity)
  have hlower := mul_le_mul_of_nonneg_left hmR (show 0 ≤ 1+R by positivity)
  nlinarith only [hupper,hlower,pow_nonneg (sub_nonneg.mpr hr) 3,sq_nonneg (R-8),hr]

/-- The same third-derivative remainder already gives the sharp unit
normalization for all normalized linear parameters of modulus at least 15. -/
theorem endpoint_wide_gaussian_large_unit (L c : ℂ) (hL : 0 ≤ L.re)
    (hc : (54/100:ℝ) ≤ c.re) (hn : ‖c‖ ≤ 1) (hlarge : 15 ≤ ‖L‖) :
    1 ≤ (1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  let R := ‖L‖
  let D := ‖∫t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖
  have h : R^2-14≤R^3*D := endpoint_wide_gaussian_large_estimate L c hL hc hn
  have hr : 15≤R := hlarge
  change 1≤(1+R)*D
  by_contra! hh
  have hu := mul_lt_mul_of_pos_right hh (show 0<R^3 by positivity)
  have hl := mul_le_mul_of_nonneg_left h (show 0≤1+R by positivity)
  nlinarith only [hu,hl,mul_nonneg (sub_nonneg.mpr hr) (show 0≤R+1 by positivity),hr]

end Borcea


