import Borcea.EndpointModerateFifteenCost

namespace Borcea.ModerateFifteen
open BorceaVariance Set MeasureTheory

/-- Error from replacing the critical-point product by the second-order
Gaussian over the entire marked segment. The upper endpoint is retained in
the third Gaussian moment. -/
theorem product_window {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W b : ℝ} (M Q : ℂ) (hM : M=∑j,q j) (hQ : Q=∑j,q j^2) (hW : W=∑j,‖q j‖^2)
    (hp : 0<a) (ha : a≤3/20) (hWp : 0<W) (hr : 0≤M.re) (hc : 0<Q.re)
    (hd : ∀u : ℝ, 0≤u → u≤a → (17/60)*W*u^2≤M.re*u+Q.re*u^2/2)
    (he : (2/5)*a*W≤M.re+a*Q.re) (hb : 0≤b)
    (hv : Real.sqrt W+‖M‖≤a*W*b) (hwm : W≤(m:ℝ))
    (hprim : ((m:ℝ)+1)*‖∫u : ℝ in 0..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a)) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤
      b*(27/400 + 1/(34*decay^2)*fraction (a^2*W) + (5/2)*Real.exp (-(17/60)*(a^2*W))) := by
  let X := a^2*W
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let C := decay*W
  have hC : 0<C := mul_pos (by norm_num [decay]) hWp
  have hV : 0≤V := by dsimp [V]; positivity
  change V≤a*W*b at hv
  have hcB : Continuous B := by dsimp [B]; fun_prop
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hiF : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (show 0<Q.re/2 by positivity)).integrableOn.mono' hcF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi; intro u hu
    dsimp [F]; rw [Complex.norm_exp,Real.exp_le_exp,←Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg hu.le hr]
  let s : Multiset ℂ := List.ofFn q
  have hs (x : ℂ) (hx : x∈s) : ‖x‖≤1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx); exact hq j
  have Hs : s.sum=M := by simp [s,hM,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simp [s,hW,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum=Q := by simp [s,hQ,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have HP (u : ℝ) : (s.map (fun q => 1-(u:ℂ)*q)).prod=B u := by
    simp [s,B,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  let E (u : ℝ) := ((20/51)*W)*(u^3*Real.exp (-C*u^2))
  have hpoint (u : ℝ) (hu : u∈Ioc 0 a) : ‖B u-F u‖≤E u := by
    have hu' := hu.2.trans ha
    have hden : 0<3*(1-u) := by linarith only [hu']
    have p := (finite_gaussian_product_bound s hs hu.1.le (by linarith only [hu'] : u<1)).1
    rw [Hw,Hs,Hq,HP] at p
    have hcub : W*u^3/(3*(1-u))≤(20/51)*W*u^3 := (div_le_iff₀ hden).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hu' (mul_nonneg hWp.le (pow_nonneg hu.1.le 3))])
    have hcub' : W*u^3/(3*(1-u))≤(1/17)*W*u^2 := hcub.trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hu' (mul_nonneg hWp.le (sq_nonneg u))])
    have e : -M.re*u-Q.re*u^2/2+W*u^3/(3*(1-u))≤ -C*u^2 := by
      dsimp only [C,decay]
      nlinarith only [hd u hu.1.le hu.2,hcub',mul_nonneg hWp.le (sq_nonneg u)]
    apply p.trans
    dsimp only [E]
    exact (mul_le_mul hcub (Real.exp_le_exp.mpr e) (Real.exp_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hWp.le) (pow_nonneg hu.1.le 3))).trans_eq (by ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hp.le
    (Filter.Eventually.of_forall (fun u (hu : u∈Ioc 0 a) => hpoint u hu))
    ((by dsimp [E]; fun_prop : Continuous E).intervalIntegrable _ _)
  change ‖∫u in (0:ℝ)..a,B u-F u‖ ≤ ∫u in (0:ℝ)..a,((20/51)*W)*(u^3*Real.exp (-C*u^2)) at hi
  rw [intervalIntegral.integral_const_mul,gaussian_cubic_interval hC] at hi
  have hnum : 1-(1+C*a^2)*Real.exp (-C*a^2)=fraction X := by
    dsimp [C,X,fraction]; congr 2 <;> ring
  rw [hnum] at hi
  have frac := fraction_nonneg (X:=X)
  have loc : V*‖∫u in (0:ℝ)..a,B u-F u‖≤b*(1/(34*decay^2))*fraction X := by
    apply (mul_le_mul hv hi (norm_nonneg _) (by positivity)).trans
    have hhh := mul_le_mul_of_nonneg_right ha (mul_nonneg hb frac)
    dsimp only [C,decay]
    field_simp [hWp.ne']
    nlinarith only [hhh]
  have eExp := Real.exp_le_exp.mpr (show -a*M.re-Q.re*a^2/2≤ -(17/60)*X by
    dsimp only [X]; linarith only [hd a hp.le le_rfl])
  have denom := (show 0<(2/5)*a*W by positivity).trans_le he
  have vdiv : V/(M.re+a*Q.re)≤(5/2)*b := (div_le_iff₀ denom).mpr (by
    nlinarith only [hv,mul_le_mul_of_nonneg_right he hb])
  have ht := finite_gaussian_far_bound M Q hp hr hc
  have tail : V*‖∫u in Ioi a,F u‖≤b*(5/2)*Real.exp (-(17/60)*X) := by
    apply (mul_le_mul_of_nonneg_left ht hV).trans
    rw [show V*(Real.exp (-a*M.re-Q.re*a^2/2)/(M.re+a*Q.re))=
        V/(M.re+a*Q.re)*Real.exp (-a*M.re-Q.re*a^2/2) by ring,mul_comm b (5/2)]
    exact mul_le_mul vdiv eExp (Real.exp_nonneg _) (by positivity)
  have exp3 := (Real.exp_le_exp.mpr (show 1-a≤1 by linarith only [hp])).trans Real.exp_one_lt_three.le
  have pv : V≤((m:ℝ)+1)*(a*b) := by
    nlinarith only [hv,mul_le_mul_of_nonneg_right (hwm.trans (by linarith : (m:ℝ)≤m+1)) (mul_nonneg hp.le hb)]
  have prim : V*‖∫u in (0:ℝ)..a,B u‖≤b*(27/400) := by
    have hpr := hprim.trans (mul_le_mul_of_nonneg_left exp3 hp.le)
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,B u‖≤a*3 at hpr
    nlinarith only [mul_le_mul_of_nonneg_right pv (norm_nonneg (∫u in (0:ℝ)..a,B u)),
      mul_le_mul_of_nonneg_left hpr (mul_nonneg hp.le hb),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2) hb]
  have tri := wide_gaussian_triangle B F hcB hcF hiF (a:=a) (h:=a) hp.le
  simp only [intervalIntegral.integral_same,norm_zero,add_zero] at tri
  change V*‖∫u in Ioi 0,F u‖≤_
  nlinarith only [mul_le_mul_of_nonneg_left tri hV,prim,loc,tail]

end Borcea.ModerateFifteen
