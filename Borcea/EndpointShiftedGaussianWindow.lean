import Borcea.EndpointModerateSixteenCost
namespace Borcea
open MeasureTheory Set BorceaVariance

/-- A real drift retained on the outer part of the marked segment discounts
the second full Gaussian moment by a fixed exponential factor. -/
theorem shifted_gaussian_product_window {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W b k d e G T K : ℝ} (M Q : ℂ) (hM : M=∑j,q j) (hQ : Q=∑j,q j^2)
    (hW : W=∑j,‖q j‖^2) (hp : 0<a) (ha : a<1) (hw : 0<W)
    (hK : 0<K) (hRem : 1≤K*(3*(1-a))) (hk : 0<k) (hd : 0<d)
    (hc : 0<Q.re) (hr : 0≤M.re) (hT : 0<T) (he : T*a*W≤M.re+a*Q.re)
    (hD : e*W*a^2≤M.re*a+Q.re*a^2/2)
    (hi : ∀u : ℝ, 0≤u → u≤a → k*W*u^2+K*W*u^3≤M.re*u+Q.re*u^2/2 ∨
        d*W*u^2+K*W*u^3+G*(a^2*W)≤M.re*u+Q.re*u^2/2)
    (hb : 0≤b) (hv : Real.sqrt W+‖M‖≤a*W*b) (hm : W≤(m:ℝ))
    (hprim : ((m:ℝ)+1)*‖∫u : ℝ in 0..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a)) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤
      b*(3*a^2+a*K*(1/(2*k^2)+Real.exp (-G*(a^2*W))/(2*d^2))+Real.exp (-e*(a^2*W))/T) := by
  let X := a^2*W
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  have hV : 0≤V := by dsimp [V]; positivity
  have cB : Continuous B := by dsimp [B]; fun_prop
  have cF : Continuous F := by dsimp [F]; fun_prop
  have iF : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (show 0<Q.re/2 by positivity)).integrableOn.mono' cF.aestronglyMeasurable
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
  let A (j u : ℝ) := (K*W)*(u^3*Real.exp (-(j*W)*u^2))
  let g := Real.exp (-G*X)
  have gp : 0≤g := Real.exp_nonneg _
  have ac (j : ℝ) : Continuous (A j) := by dsimp [A]; fun_prop
  have point (u : ℝ) (hu : u∈Ioc 0 a) : ‖B u-F u‖ ≤ A k u+g*A d u := by
    have hu0 := hu.1.le
    have hua := hu.2.trans_lt ha
    have p := (finite_gaussian_product_bound s hs hu0 hua).1
    rw [Hw,Hs,Hq,HP] at p
    have d3 : 1≤K*(3*(1-u)) := by nlinarith only [hRem,mul_le_mul_of_nonneg_left hu.2 hK.le]
    have cub : W*u^3/(3*(1-u))≤K*W*u^3 := (div_le_iff₀ (by linarith only [hua])).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right d3 (mul_nonneg hw.le (pow_nonneg hu0 3))])
    apply p.trans
    rcases hi u hu0 hu.2 with h | h
    · apply le_trans _ (le_add_of_nonneg_right (show 0≤g*A d u by dsimp only [A]; positivity))
      exact (mul_le_mul cub (Real.exp_le_exp.mpr (show -M.re*u-Q.re*u^2/2+W*u^3/(3*(1-u))≤ -(k*W)*u^2 by linarith only [cub,h]))
        (Real.exp_nonneg _) (by positivity)).trans_eq (by dsimp [A]; ring)
    · apply le_trans _ (le_add_of_nonneg_left (show 0≤A k u by dsimp only [A]; positivity))
      have e' : -M.re*u-Q.re*u^2/2+W*u^3/(3*(1-u))≤ -G*X+ -(d*W)*u^2 := by dsimp only [X]; linarith only [h,cub]
      exact (mul_le_mul cub (Real.exp_le_exp.mpr e') (Real.exp_nonneg _) (by positivity)).trans_eq (by
        dsimp only [A,g]; rw [Real.exp_add]; ring)
  have bound (j : ℝ) (hj : 0<j) : (∫u in (0:ℝ)..a,A j u)≤(K/W)/(2*j^2) := by
    dsimp only [A]
    rw [intervalIntegral.integral_const_mul,gaussian_cubic_interval (mul_pos hj hw)]
    have hn : 1-(1+j*W*a^2)*Real.exp (-(j*W)*a^2)≤1 := sub_le_self _ (by positivity)
    calc _ ≤ K*W*(1/(2*(j*W)^2)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (by positivity)) (by positivity)
         _ = _ := by field_simp <;> ring
  have ii := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hp.le (Filter.Eventually.of_forall point)
    (((ac k).add ((ac d).const_mul g)).intervalIntegrable _ _)
  change _≤(∫u in (0:ℝ)..a,A k u+g*A d u) at ii
  rw [intervalIntegral.integral_add ((ac k).intervalIntegrable _ _) (((ac d).const_mul g).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul g (A d)] at ii
  have ie := ii.trans (add_le_add (bound k hk) (mul_le_mul_of_nonneg_left (bound d hd) gp))
  have err := mul_le_mul hv ie (norm_nonneg _) (by positivity)
  change V*‖∫u in (0:ℝ)..a,B u-F u‖≤_ at err
  have hl := finite_gaussian_far_bound M Q hp hr hc
  have dec : Real.exp (-a*M.re-Q.re*a^2/2)≤Real.exp (-e*X) := Real.exp_le_exp.mpr (by
    dsimp [X]; linarith only [hD])
  have denom := (show 0<T*a*W by positivity).trans_le he
  have vd : V/(M.re+a*Q.re)≤b/T := by
    rw [div_le_div_iff₀ denom hT]
    nlinarith only [mul_le_mul_of_nonneg_right hv hT.le,mul_le_mul_of_nonneg_right he hb]
  have ht : V*‖∫u in Ioi a,F u‖≤(b/T)*Real.exp (-e*X) := by
    apply (mul_le_mul_of_nonneg_left hl hV).trans
    rw [show V*(Real.exp (-a*M.re-Q.re*a^2/2)/(M.re+a*Q.re))=V/(M.re+a*Q.re)*Real.exp (-a*M.re-Q.re*a^2/2) by ring]
    exact mul_le_mul vd dec (Real.exp_nonneg _) (by positivity)
  have ex := (Real.exp_le_exp.mpr (show 1-a≤1 by linarith only [hp])).trans Real.exp_one_lt_three.le
  have pv : V≤((m:ℝ)+1)*(a*b) := by
    nlinarith only [hv,mul_le_mul_of_nonneg_right (hm.trans (by linarith : (m:ℝ)≤m+1)) (mul_nonneg hp.le hb)]
  have prim : V*‖∫u in (0:ℝ)..a,B u‖≤b*(3*a^2) := by
    have p := hprim.trans (mul_le_mul_of_nonneg_left ex hp.le)
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,B u‖≤a*3 at p
    nlinarith only [mul_le_mul_of_nonneg_right pv (norm_nonneg (∫u in (0:ℝ)..a,B u)),
      mul_le_mul_of_nonneg_left p (mul_nonneg hp.le hb)]
  have tri := wide_gaussian_triangle B F cB cF iF (a:=a) (h:=a) hp.le
  simp only [intervalIntegral.integral_same,norm_zero,add_zero] at tri
  have er : V*‖∫u in (0:ℝ)..a,B u-F u‖≤b*a*K*(1/(2*k^2)+g/(2*d^2)) := err.trans_eq (by field_simp)
  change V*‖∫u in Ioi 0,F u‖≤b*(3*a^2+a*K*(1/(2*k^2)+g/(2*d^2))+Real.exp (-e*X)/T)
  calc
    _ ≤ (V*‖∫u in (0:ℝ)..a,B u‖ + V*‖∫u in (0:ℝ)..a,B u-F u‖)+V*‖∫u in Ioi a,F u‖ := by simpa only [mul_add] using mul_le_mul_of_nonneg_left tri hV
    _ ≤ _ := (add_le_add (add_le_add prim er) ht).trans_eq (by ring)

end Borcea
