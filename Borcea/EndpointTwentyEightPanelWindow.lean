import Borcea.EndpointTwentyEightPanels
import Borcea.EndpointModerateSixteenTransfer
namespace Borcea.TwentyEightPanels
open BorceaVariance Set MeasureTheory

private theorem panel_integral (f : ℝ→ℂ) (h : Continuous f) (U : ℕ→ℝ)
    (hb : ∀ i<128, ∀ t∈Icc (node i:ℝ) (node (i+1):ℝ), ‖f t‖≤U i) :
    ‖∫t in (0:ℝ)..1,f t‖≤(1/128)*∑i∈Finset.range 128,U i := by
  let x (i : ℕ) : ℝ := node i
  have xv (i : ℕ) : x i=(i:ℝ)/128 := by dsimp [x,node,InnerTwentyPanels.node]; push_cast; rfl
  have step (i : ℕ) : x (i+1)-x i=1/128 := by rw [xv,xv]; push_cast; ring
  have sum := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=x) (n:=128)
    (fun i _=>h.intervalIntegrable (x i) (x (i+1)))
  rw [xv 0,xv 128] at sum
  norm_num at sum
  rw [←sum,Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
  intro i hi
  have up := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume)
    (show x i≤x (i+1) by linarith only [step i])
    (Filter.Eventually.of_forall (fun t ht => hb i (Finset.mem_range.mp hi) t ⟨ht.1.le,ht.2⟩))
    ((continuous_const : Continuous (fun _ : ℝ=>U i)).intervalIntegrable _ _)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,step] using up

theorem row_window {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1) (b : Row) (high : Bool)
    {a W J : ℝ} (M Q : ℂ) (hM : M=∑j,q j) (hQ : Q=∑j,q j^2) (hW : W=∑j,‖q j‖^2)
    (hw : 0<W) (hp : 0<a) (aL : 1/4≤a) (au : a≤b.au) (aU : (b.au:ℝ)≤7/25)
    (xL : 0≤(b.xl:ℝ)) (xl : (b.xl:ℝ)≤a^2*W) (xu : a^2*W≤b.xu)
    (hr : 0≤M.re) (hc : Q.re=W-2*J)
    (hj : a*J≤2*(1+a)*M.re)
    (sharp : 3/10≤J/W → J/W≤(1219/500)*(M.re/(a*W)))
    (hV : Real.sqrt W+‖M‖≤a*W*(241/200+(b.rootBound:ℝ)-(9/4)/(b.xu:ℝ)))
    (jl : (lower high:ℝ)≤J/W) (ju : J/W≤(upper high:ℝ))
    (damp : high=true → ∀u, 0≤u → u≤a → ‖∏i,(1-(u:ℂ)*q i)‖≤Real.exp ((-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q).re))
    (prim : (Real.sqrt W+‖M‖)*‖∫u : ℝ in 0..a,∏j,(1-(u:ℂ)*q j)‖≤(241/200+(b.rootBound:ℝ)-(9/4)/(b.xu:ℝ))*(b.prim:ℝ)) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤(cost b high:ℝ) := by
  let X := a^2*W
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let H := 241/200+(b.rootBound:ℝ)-(9/4)/(b.xu:ℝ)
  let j := J/W
  let r := M.re/(a*W)
  let A : ℝ := b.au
  let Y : ℝ := b.xl
  let Z : ℝ := b.xu
  let P := ∑i∈Finset.range 128,(panel b high i:ℝ)
  let U : ℝ := upper high
  let K : ℝ := cone b high
  let T := U/K+1-2*U
  let D := U/K+1/2-U
  let E := (SmallMassGrid.negExp (stop b high*b.xl):ℝ)
  have wp := mul_pos hp hw
  have xv : 0<X := by dsimp only [X]; positivity
  have vp : 0≤V := by dsimp only [V]; positivity
  change V≤a*W*H at hV
  have h0 : 0≤H := nonneg_of_mul_nonneg_right (vp.trans hV) wp
  have a0 : 0≤A := hp.le.trans au
  have k1 : 1≤K := by cases high <;> norm_num [K,cone] <;> linarith only [a0]
  have kp : 0<K := by linarith only [k1]
  have hu0 : 0≤U := by cases high <;> norm_num [U,upper]
  have hu1 : U≤2/5 := by cases high <;> norm_num [U,upper]
  have tp : 0<T := by dsimp only [T]; linarith only [hu1,div_nonneg hu0 kp.le]
  have dp : 0<D := by dsimp only [D]; linarith only [hu1,div_nonneg hu0 kp.le]
  have cB : Continuous B := by dsimp [B]; fun_prop
  have cF : Continuous F := by dsimp [F]; fun_prop
  have Jv : J=j*W := by dsimp only [j]; field_simp
  have rv : M.re=r*(a*W) := by dsimp only [r]; field_simp
  have rp : 0≤r := div_nonneg hr wp.le
  have js : j≤2*(1+a)*r := by
    apply (mul_le_mul_iff_left₀ wp).mp
    rw [rv,Jv] at hj
    nlinarith only [hj]
  have j4 : j≤2/5 := ju.trans hu1
  have cp : 0<Q.re := by nlinarith only [hc,Jv,mul_le_mul_of_nonneg_right j4 hw.le,hw]
  have iF : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (show 0<Q.re/2 by positivity)).integrableOn.mono' cF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi; intro u hu
    dsimp [F]; rw [Complex.norm_exp,Real.exp_le_exp,←Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg hu.le hr]
  let s : Multiset ℂ := List.ofFn q
  have hq' (x : ℂ) (hx : x∈s) : ‖x‖≤1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx); exact hq i
  have Hs : s.sum=M := by simp [s,hM,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simp [s,hW,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum=Q := by simp [s,hQ,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have HP (u : ℝ) : (s.map (fun q => 1-(u:ℂ)*q)).prod=B u := by
    simp [s,B,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  have nval (i : ℕ) : (node i:ℝ)=(i:ℝ)/128 := by dsimp [node,InnerTwentyPanels.node]; push_cast; rfl
  have pt (i : ℕ) (hi : i<128) (t : ℝ) (ht : t∈Icc (node i:ℝ) (node (i+1):ℝ)) :
      ‖B (a*t)-F (a*t)‖≤(panel b high i:ℝ) := by
    have nl : (0:ℝ)≤node i := by rw [nval]; positivity
    have nu : (node (i+1):ℝ)≤1 := by rw [nval]; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (show i+1≤128 by omega))
    have t0 := nl.trans ht.1
    have u0 := mul_nonneg hp.le t0
    have ua := mul_le_of_le_one_right hp.le (ht.2.trans nu)
    have eq : (-(↑(a*t):ℂ)*M-(( (a*t)^2/2:ℝ):ℂ)*Q).re =
        -(X*(r*t+(1/2-j)*t^2)) := by
      rw [←Complex.ofReal_neg]
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      dsimp only [X]; rw [rv,hc,Jv]; ring
    apply panel_bound b high rfl rfl hp.le au aU (aL.trans au) xL xl xu rp js jl ju sharp nl ht.1 ht.2 nu
    dsimp only
    let S := X*a*t^3/(3*(1-a*t))
    have es : W*(a*t)^3/(3*(1-a*t))=S := by dsimp only [S,X]; ring
    cases high with
    | false =>
      have g := finite_gaussian_product_exponential_difference s hq' u0 (ua.trans_lt (lt_of_le_of_lt (au.trans aU) (by norm_num)))
      rw [Hs,Hw,Hq,HP] at g
      change _≤Real.exp _*(Real.exp (W*(a*t)^3/(3*(1-a*t)))-1) at g
      rw [eq,es] at g; exact g
    | true =>
      have dd := damp rfl (a*t) u0 ua
      have dd' : ‖(s.map (fun q=>1-(↑(a*t):ℂ)*q)).prod‖≤Real.exp
          ((-(↑(a*t):ℂ)*s.sum-(((a*t)^2/2:ℝ):ℂ)*(s.map (fun q=>q^2)).sum).re) := by
        rw [Hs,Hq,HP]; exact dd
      have g := quarter_signed_exponential_difference s hq' u0 (ua.trans_lt (lt_of_le_of_lt (au.trans aU) (by norm_num))) dd'
      rw [Hs,Hw,Hq,HP] at g
      change _≤Real.exp _*(W*(a*t)^3/(3*(1-a*t))) at g
      rw [eq,es] at g; exact g
  let f (t : ℝ) := B (a*t)-F (a*t)
  have csub : Continuous f := by dsimp only [f]; fun_prop
  have qbound := panel_integral f csub (fun i=>(panel b high i:ℝ)) pt
  have sc := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) (fun u=>B u-F u) a
  simp only [mul_zero,mul_one,Complex.real_smul] at sc
  have ib : ‖∫u in (0:ℝ)..a,B u-F u‖≤a*((1/128)*P) := by
    rw [←sc,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left qbound hp.le
  have p0 : 0≤P := by
    have := (norm_nonneg _).trans qbound
    change 0≤1/128*P at this; linarith only [this]
  have err : V*‖∫u in (0:ℝ)..a,B u-F u‖≤H*(Z/128*P) := by
    apply (mul_le_mul hV ib (norm_nonneg _) (by positivity)).trans
    dsimp only [Z]; nlinarith only [mul_le_mul_of_nonneg_right xu (mul_nonneg h0 p0)]
  have J0 : 0≤U-j := sub_nonneg.mpr ju
  have boundDen (jk : j≤K*r) : U/K-U≤r-j := by
    have rd : j/K≤r := (div_le_iff₀ kp).mpr (by linarith only [jk])
    have ku : 1/K≤1 := (div_le_one kp).mpr k1
    have g : (U-j)/K≤U-j := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_right J0 (by simpa only [one_div] using ku)
    rw [sub_div] at g; linarith only [g,rd]
  have dg : U/K-U≤r-j := by
    cases hh : high with
    | true =>
      apply boundDen
      have ke : K=2*(1+A) := by simp [K,cone,hh,A]
      rw [ke]
      nlinarith only [js,mul_le_mul_of_nonneg_right au rp]
    | false =>
      by_cases small : 3/10≤j
      · apply boundDen
        have ke : K=1219/500 := by norm_num [K,cone,hh]
        rw [ke]; exact sharp small
      have g : j≤(64/25)*r := by nlinarith only [js,mul_le_mul_of_nonneg_right (au.trans aU) rp]
      norm_num [U,upper,K,cone,hh]
      nlinarith only [le_of_not_ge small,g]
  have de : T*a*W≤M.re+a*Q.re := by
    have h : T≤r+1-2*j := by dsimp only [T]; linarith only [dg,J0]
    rw [rv,hc,Jv]; nlinarith only [mul_le_mul_of_nonneg_right h wp.le]
  have ee : D*X≤a*M.re+Q.re*a^2/2 := by
    have h : D≤r+1/2-j := by dsimp only [D]; linarith only [dg]
    rw [rv,hc,Jv]; dsimp only [X]; nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg a) hw.le)]
  have ee' : D*Y≤a*M.re+Q.re*a^2/2 := by
    exact (mul_le_mul_of_nonneg_left xl dp.le).trans ee
  have E' : Real.exp (-a*M.re-Q.re*a^2/2)≤E := by
    apply (Real.exp_le_exp.mpr (show -a*M.re-Q.re*a^2/2≤ -(D*Y) by linarith only [ee'])).trans
    have dd : (stop b high:ℝ)=D := by dsimp only [stop,D,K,A,U]; push_cast; rfl
    have ds : 0≤(stop b high*b.xl:ℝ) := by push_cast; rw [dd]; exact mul_nonneg dp.le xL
    have H' := SmallMassGrid.negExp_sound (stop b high*b.xl) ((Rat.cast_nonneg (K:=ℝ)).mp (by simpa only [Rat.cast_mul] using ds))
    dsimp only [E,Y]; push_cast at H'; rw [dd] at H'; exact H'
  have denp := (show 0<T*a*W by positivity).trans_le de
  have frac : V/(M.re+a*Q.re)≤H/T := (div_le_div_iff₀ denp tp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hV tp.le,mul_le_mul_of_nonneg_right de h0])
  have ft := finite_gaussian_far_bound M Q hp hr cp
  have tail : V*‖∫u in Ioi a,F u‖≤(H/T)*E := by
    apply (mul_le_mul_of_nonneg_left ft vp).trans
    rw [show V*(Real.exp (-a*M.re-Q.re*a^2/2)/(M.re+a*Q.re))=V/(M.re+a*Q.re)*Real.exp (-a*M.re-Q.re*a^2/2) by ring]
    exact mul_le_mul frac E' (Real.exp_nonneg _) (by positivity)
  have tri := wide_gaussian_triangle B F cB cF iF (a:=a) (h:=a) hp.le
  simp only [intervalIntegral.integral_same,norm_zero,add_zero] at tri
  change V*‖∫u in Ioi 0,F u‖≤_
  calc _ ≤ (V*‖∫u in (0:ℝ)..a,B u‖+V*‖∫u in (0:ℝ)..a,B u-F u‖)+V*‖∫u in Ioi a,F u‖ := by simpa only [mul_add] using mul_le_mul_of_nonneg_left tri vp
       _ ≤ _ := (add_le_add (add_le_add prim err) tail).trans_eq (by dsimp only [cost,H,A,T,E,P,Z,U,K,slope]; push_cast; ring)
end Borcea.TwentyEightPanels
