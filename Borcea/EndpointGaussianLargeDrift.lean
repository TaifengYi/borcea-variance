import Borcea.ExteriorGaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Borcea
open Set MeasureTheory Filter
open scoped Topology

/-- Three integrations by parts on a half-line control the large linear
parameter in the complex half-Gaussian, uniformly in its quadratic coefficient. -/
theorem gaussian_large_with_drift (L c : ℂ) {b A : ℝ} (bp : 0<b) (ap : 0<A)
    (envelope : ∀t : ℝ, 0≤t → Real.exp (-L.re*t-c.re*t^2/2)≤A*Real.exp (-b*t)) (hn : ‖c‖ ≤ 1) :
    ‖L‖^2-(1+A*(3/b^2+6/b^4)) ≤ ‖L‖^3*‖∫t : ℝ in Ioi 0,
      Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let g (k : ℕ) (t : ℝ) := A*(t^k*Real.exp (-b*t))
  let J (t : ℝ) := (3*c^2*(t:ℂ)-c^3*(t:ℂ)^3)*F t
  let V (t : ℝ) := (L^2-L*c*(t:ℂ)+c^2*(t:ℂ)^2-c)*F t
  have hF (t : ℝ) (ht : 0 ≤ t) : ‖F t‖ ≤ A*Real.exp (-b*t) := by
    dsimp only [F]
    rw [Complex.norm_exp,← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    convert envelope t ht using 2 <;> ring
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
    have H : IntegrableOn (fun t : ℝ=>t^k*Real.exp (-b*t)) (Ioi 0) := by
      simpa only [Real.rpow_natCast,Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(k:ℝ))
          (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) bp)
    exact H.const_mul A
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
      (mul_nonneg ap.le (Real.exp_pos (-b*t)).le),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (pow_nonneg ht 3))
      (mul_nonneg ap.le (Real.exp_pos (-b*t)).le)]
  have hg13 : IntegrableOn (fun t => 3*g 1 t+g 3 t) (Ioi 0) :=
    ((hg 1).const_mul _).add (hg 3)
  have hIJ : IntegrableOn J (Ioi 0) := by
    apply hg13.mono' (show Continuous J by dsimp [J,F]; fun_prop).aestronglyMeasurable
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hJn t ht.le)
  have hlim (k : ℕ) : Tendsto (fun t : ℝ => (t:ℂ)^k*F t) atTop (𝓝 0) := by
    have hdec : Tendsto (fun t : ℝ => t^k*Real.exp (-b*t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b bp
    have lim : Tendsto (fun t : ℝ=>t^k*(A*Real.exp (-b*t))) atTop (𝓝 0) := by
      simpa only [mul_zero,mul_left_comm] using hdec.const_mul A
    apply squeeze_zero_norm' _ lim
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤t)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) k)
    exact hF t (by linarith)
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
      A*(b^(-((k:ℝ)+1)/1)*(1/1)*Real.Gamma (((k:ℝ)+1)/1)) := by
    dsimp only [g];rw [integral_const_mul]
    congr 1
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      (integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=(k:ℝ)) (by norm_num)
        (by linarith [Nat.cast_nonneg (α:=ℝ) k]) bp)
  rw [integral_add ((hg 1).const_mul _) (hg 3),integral_const_mul,hm,hm] at hJ
  norm_num [Real.rpow_neg bp.le, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hJ
  have he : L^2 = L^3*(∫ t in Ioi (0:ℝ),F t)+c-(∫ t in Ioi (0:ℝ),J t) := by
    linear_combination hid
  have hb := calc
    ‖L^2‖ = ‖L^3*(∫ t in Ioi (0:ℝ),F t)+c-(∫ t in Ioi (0:ℝ),J t)‖ := congrArg norm he
    _ ≤ ‖L^3*(∫ t in Ioi (0:ℝ),F t)‖+‖c‖+‖∫ t in Ioi (0:ℝ),J t‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  simp only [norm_mul,norm_pow] at hb
  change ‖L‖^2-(1+A*(3/b^2+6/b^4)) ≤ ‖L‖^3*‖∫t : ℝ in Ioi 0,F t‖
  have nn : 3*(b^2)⁻¹+6*(b^4)⁻¹=3/b^2+6/b^4 := by ring
  nlinarith only [hb,hn,hJ,congrArg (fun x:ℝ=>A*x) nn]


end Borcea

