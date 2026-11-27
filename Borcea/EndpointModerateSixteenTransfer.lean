import Borcea.EndpointModerateSixteenCost

namespace Borcea.ModerateSixteen
open BorceaVariance Set MeasureTheory

/-- Error from replacing the critical-point product by the second-order
Gaussian over the entire marked segment. The upper endpoint is retained in
the third Gaussian moment. -/
theorem product_window {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W b : ℝ} (M Q : ℂ) (hM : M=∑j,q j) (hQ : Q=∑j,q j^2) (hW : W=∑j,‖q j‖^2)
    (hp : 0<a) (ha : a≤4/25) (hWp : 0<W) (hr : 0≤M.re) (hc : 0<Q.re)
    (hd : ∀u : ℝ, 0≤u → u≤a → (7/25)*W*u^2≤M.re*u+Q.re*u^2/2)
    (hiD : ∀u : ℝ, 0≤u → u≤(7/10)*a → (7/20)*W*u^2≤M.re*u+Q.re*u^2/2)
    (he : (39/100)*a*W≤M.re+a*Q.re) (hb : 0≤b)
    (hv : Real.sqrt W+‖M‖≤a*W*b) (hwm : W≤(m:ℝ))
    (hprim : ((m:ℝ)+1)*‖∫u : ℝ in 0..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a)) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤
      b*cost (moment (3/10) (49/100*(a^2*W))) (moment (27/125) (a^2*W))
        (moment (27/125) (49/100*(a^2*W))) ((100/39)*Real.exp (-(7/25)*(a^2*W))) := by
  let X := a^2*W
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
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
  let E (k u : ℝ) := ((2/5)*W)*(u^3*Real.exp (-(k*W)*u^2))
  let h := (7/10)*a
  have hp' : 0≤h := by dsimp [h]; positivity
  have hh' : h≤a := by dsimp [h]; linarith only [hp]
  have hpoint {u k : ℝ} (hu : 0≤u) (hh : u≤a)
      (hdec : k*W*u^2+(2/5)*W*u^3≤M.re*u+Q.re*u^2/2) : ‖B u-F u‖≤E k u := by
    have hua := hh.trans ha
    have hden : 0<3*(1-u) := by linarith only [hua]
    have p := (finite_gaussian_product_bound s hs hu (by linarith only [hua] : u<1)).1
    rw [Hw,Hs,Hq,HP] at p
    have cube : W*u^3/(3*(1-u))≤(2/5)*W*u^3 := (div_le_iff₀ hden).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hua (mul_nonneg hWp.le (pow_nonneg hu 3)),
        mul_nonneg hWp.le (pow_nonneg hu 3)])
    apply p.trans
    dsimp only [E]
    exact (mul_le_mul cube (Real.exp_le_exp.mpr (show -M.re*u-Q.re*u^2/2+W*u^3/(3*(1-u))≤ -(k*W)*u^2
      by linarith only [cube,hdec])) (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
  have hinner (u : ℝ) (hu : u∈Ioc 0 h) : ‖B u-F u‖≤E (3/10) u := by
    apply hpoint hu.1.le (hu.2.trans hh')
    have hua := hu.2.trans (show h≤(7/10)*(4/25) from mul_le_mul_of_nonneg_left ha (by norm_num))
    nlinarith only [hiD u hu.1.le hu.2,mul_le_mul_of_nonneg_right hua (mul_nonneg hWp.le (sq_nonneg u)),
      mul_nonneg hWp.le (sq_nonneg u)]
  have houter (u : ℝ) (hu : u∈Ioc h a) : ‖B u-F u‖≤E (27/125) u := by
    have u0 := hp'.trans hu.1.le
    apply hpoint u0 hu.2
    nlinarith only [hd u u0 hu.2,mul_le_mul_of_nonneg_right (hu.2.trans ha) (mul_nonneg hWp.le (sq_nonneg u))]
  have econt (k : ℝ) : Continuous (E k) := by dsimp [E]; fun_prop
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hp'
    (Filter.Eventually.of_forall hinner) ((econt _).intervalIntegrable _ _)
  have ho := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hh'
    (Filter.Eventually.of_forall houter) ((econt _).intervalIntegrable _ _)
  have cubic (k y : ℝ) (hk : 0<k) : (∫u in (0:ℝ)..y,E k u)=(2/5)/W*moment k (y^2*W) := by
    dsimp only [E,moment]
    rw [intervalIntegral.integral_const_mul,gaussian_cubic_interval (mul_pos hk hWp)]
    rw [show -(k*W)*y^2= -k*(y^2*W) by ring,show k*W*y^2=k*(y^2*W) by ring]
    field_simp <;> ring
  have haInt := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hcB.sub hcF).intervalIntegrable (0:ℝ) h) ((hcB.sub hcF).intervalIntegrable h a)
  have eInt := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((econt (27/125)).intervalIntegrable (0:ℝ) h) ((econt _).intervalIntegrable h a)
  have htri := norm_add_le (∫u in (0:ℝ)..h,B u-F u) (∫u in h..a,B u-F u)
  simp only [Pi.sub_apply] at haInt
  rw [haInt] at htri
  rw [cubic _ h (by norm_num)] at hi
  rw [cubic _ h (by norm_num),cubic _ a (by norm_num)] at eInt
  have hhs : h^2*W=(49/100)*X := by dsimp only [h,X]; ring
  rw [hhs] at hi eInt
  let Z := moment (3/10) (49/100*X)+moment (27/125) X-moment (27/125) (49/100*X)
  have hInt : ‖∫u in (0:ℝ)..a,B u-F u‖≤(2/5)/W*Z := by
    change _+_=(2/5)/W*moment (27/125) X at eInt
    dsimp only [Z]
    linarith only [htri,hi,ho,eInt]
  have z0 : 0≤Z := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hInt) (by positivity)
  have loc : V*‖∫u in (0:ℝ)..a,B u-F u‖≤b*(8/125)*Z := by
    apply (mul_le_mul hv hInt (norm_nonneg _) (by positivity)).trans
    rw [show a*W*b*((2/5)/W*Z)=a*(2/5)*(b*Z) by field_simp <;> ring]
    nlinarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hb z0)]
  have eExp := Real.exp_le_exp.mpr (show -a*M.re-Q.re*a^2/2≤ -(7/25)*X by
    dsimp only [X]; linarith only [hd a hp.le le_rfl])
  have denom := (show 0<(39/100)*a*W by positivity).trans_le he
  have vdiv : V/(M.re+a*Q.re)≤(100/39)*b := (div_le_iff₀ denom).mpr (by
    nlinarith only [hv,mul_le_mul_of_nonneg_right he hb])
  have ht := finite_gaussian_far_bound M Q hp hr hc
  have tail : V*‖∫u in Ioi a,F u‖≤b*(100/39)*Real.exp (-(7/25)*X) := by
    apply (mul_le_mul_of_nonneg_left ht hV).trans
    rw [show V*(Real.exp (-a*M.re-Q.re*a^2/2)/(M.re+a*Q.re))=
        V/(M.re+a*Q.re)*Real.exp (-a*M.re-Q.re*a^2/2) by ring,mul_comm b (100/39)]
    exact mul_le_mul vdiv eExp (Real.exp_nonneg _) (by positivity)
  have exp3 := (Real.exp_le_exp.mpr (show 1-a≤1 by linarith only [hp])).trans Real.exp_one_lt_three.le
  have pv : V≤((m:ℝ)+1)*(a*b) := by
    nlinarith only [hv,mul_le_mul_of_nonneg_right (hwm.trans (by linarith : (m:ℝ)≤m+1)) (mul_nonneg hp.le hb)]
  have prim : V*‖∫u in (0:ℝ)..a,B u‖≤b*(48/625) := by
    have hpr := hprim.trans (mul_le_mul_of_nonneg_left exp3 hp.le)
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,B u‖≤a*3 at hpr
    nlinarith only [mul_le_mul_of_nonneg_right pv (norm_nonneg (∫u in (0:ℝ)..a,B u)),
      mul_le_mul_of_nonneg_left hpr (mul_nonneg hp.le hb),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2) hb]
  have tri := wide_gaussian_triangle B F hcB hcF hiF (a:=a) (h:=a) hp.le
  simp only [intervalIntegral.integral_same,norm_zero,add_zero] at tri
  change V*‖∫u in Ioi 0,F u‖≤_
  dsimp only [cost,Z] at *
  nlinarith only [mul_le_mul_of_nonneg_left tri hV,prim,loc,tail]

end Borcea.ModerateSixteen
