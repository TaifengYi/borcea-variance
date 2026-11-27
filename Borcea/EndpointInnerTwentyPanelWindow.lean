import Borcea.EndpointInnerTwentyPanels
import Borcea.EndpointModerateSixteenTransfer
namespace Borcea.InnerTwentyPanels
open BorceaVariance Set MeasureTheory

private theorem panel_integral (f : ℝ→ℂ) (h : Continuous f) (U : ℕ→ℝ)
    (hb : ∀ i<128, ∀ t∈Icc (node i:ℝ) (node (i+1):ℝ), ‖f t‖≤U i) :
    ‖∫t in (0:ℝ)..1,f t‖≤(1/128)*∑i∈Finset.range 128,U i := by
  let x (i : ℕ) : ℝ := node i
  have xv (i : ℕ) : x i=(i:ℝ)/128 := by dsimp [x,node]; push_cast; rfl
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

theorem row_window {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1) (b : Row)
    {a W J : ℝ} (M Q : ℂ) (hM : M=∑j,q j) (hQ : Q=∑j,q j^2) (hW : W=∑j,‖q j‖^2)
    (hw : 0<W) (hp : 0<a) (al : (b.al:ℝ)≤a) (au : a≤b.au) (aU : (b.au:ℝ)≤1/5) (aL : 0≤(b.al:ℝ))
    (xL : 0≤(b.xl:ℝ)) (xl : (b.xl:ℝ)≤a^2*W) (xu : a^2*W≤b.xu) (xU : (b.xu:ℝ)≤46)
    (hr : 0≤M.re) (hs : 6*M.re≤a*W) (hc : Q.re=W-2*J)
    (hj : a*J≤2*(1+a)*M.re)
    (hV : Real.sqrt W+‖M‖≤a*W*(11/10+(b.rootBound:ℝ)-1/(b.xu:ℝ)))
    (hm : W≤(m:ℝ)) (hprim : ((m:ℝ)+1)*‖∫u : ℝ in 0..a,∏j,(1-(u:ℂ)*q j)‖≤a*Real.exp (1-a)) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤(cost b:ℝ) := by
  let X := a^2*W
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let H := 11/10+(b.rootBound:ℝ)-1/(b.xu:ℝ)
  let j := J/W
  let r := M.re/(a*W)
  let A : ℝ := b.au
  let L : ℝ := b.al
  let Y : ℝ := b.xl
  let Z : ℝ := b.xu
  let P := ∑i∈Finset.range 128,(panel b i:ℝ)
  let T := 1/2-2*A/3
  let D := (1-A)/3
  let E := (SmallMassGrid.negExp ((1-b.au)/3*b.xl):ℝ)
  have wp := mul_pos hp hw
  have xv : 0<X := by dsimp only [X]; positivity
  have vp : 0≤V := by dsimp only [V]; positivity
  change V≤a*W*H at hV
  have h0 : 0≤H := nonneg_of_mul_nonneg_right (vp.trans hV) wp
  have tp : 0<T := by dsimp only [T,A]; linarith only [aU]
  have dp : 0<D := by dsimp only [D,A]; linarith only [aU]
  have a0 : 0≤A := hp.le.trans au
  have cB : Continuous B := by dsimp [B]; fun_prop
  have cF : Continuous F := by dsimp [F]; fun_prop
  have Jv : J=j*W := by dsimp only [j]; field_simp
  have rv : M.re=r*(a*W) := by dsimp only [r]; field_simp
  have rp : 0≤r := div_nonneg hr wp.le
  have ru : r≤1/6 := (div_le_iff₀ wp).mpr (by linarith only [hs])
  have js : j≤2*(1+a)*r := by
    apply (mul_le_mul_iff_left₀ wp).mp
    rw [rv,Jv] at hj
    nlinarith only [hj]
  have j4 : j≤2/5 := by nlinarith only [js,mul_le_mul_of_nonneg_right (au.trans aU) rp,ru]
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
  have nval (i : ℕ) : (node i:ℝ)=(i:ℝ)/128 := by dsimp [node]; push_cast; rfl
  have pt (i : ℕ) (hi : i<128) (t : ℝ) (ht : t∈Icc (node i:ℝ) (node (i+1):ℝ)) :
      ‖B (a*t)-F (a*t)‖≤(panel b i:ℝ) := by
    have nl : (0:ℝ)≤node i := by rw [nval]; positivity
    have nu : (node (i+1):ℝ)≤1 := by rw [nval]; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (show i+1≤128 by omega))
    have t0 := nl.trans ht.1
    have u0 := mul_nonneg hp.le t0
    have ua := mul_le_of_le_one_right hp.le (ht.2.trans nu)
    have g := finite_gaussian_product_exponential_difference s hq' u0 (ua.trans_lt (lt_of_le_of_lt (au.trans aU) (by norm_num)))
    rw [Hs,Hw,Hq,HP] at g
    have eq : (-(↑(a*t):ℂ)*M-(( (a*t)^2/2:ℝ):ℂ)*Q).re =
        -(X*(r*t+(1/2-j)*t^2)) := by
      rw [←Complex.ofReal_neg]
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      dsimp only [X]; rw [rv,hc,Jv]; ring
    change _≤Real.exp _*(Real.exp (W*(a*t)^3/(3*(1-a*t)))-1) at g
    rw [eq,show W*(a*t)^3/(3*(1-a*t))=X*a*t^3/(3*(1-a*t)) by dsimp only [X]; ring] at g
    exact g.trans (panel_bound b rfl rfl hp.le au aU xL xl xu xU rp ru js nl ht.1 ht.2 nu)
  let f (t : ℝ) := B (a*t)-F (a*t)
  have csub : Continuous f := by dsimp only [f]; fun_prop
  have qbound := panel_integral f csub (fun i=>(panel b i:ℝ)) pt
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
  have hθ : a*J≤2*(1+A)*M.re := by nlinarith only [hj,mul_le_mul_of_nonneg_right au hr]
  have de : T*a*W≤M.re+a*Q.re := by
    dsimp only [T]
    nlinarith only [hθ,congrArg (fun u:ℝ=>a*u) hc,mul_le_mul_of_nonneg_left hs (show 0≤3+4*A by positivity)]
  have ee : D*X≤a*M.re+Q.re*a^2/2 := by
    dsimp only [D,X]
    nlinarith only [mul_le_mul_of_nonneg_right hθ hp.le,congrArg (fun u:ℝ=>a^2*u) hc,
      mul_le_mul_of_nonneg_left hs (show 0≤a*(1+2*A) by positivity)]
  have ee' : D*Y≤a*M.re+Q.re*a^2/2 := by
    exact (mul_le_mul_of_nonneg_left xl dp.le).trans ee
  have E' : Real.exp (-a*M.re-Q.re*a^2/2)≤E := by
    apply (Real.exp_le_exp.mpr (show -a*M.re-Q.re*a^2/2≤ -(D*Y) by linarith only [ee'])).trans
    dsimp only [E,D,Y,A]
    have dn : 0≤((1-(b.au:ℝ))/3)*(b.xl:ℝ) := mul_nonneg dp.le xL
    have H' := SmallMassGrid.negExp_sound ((1-b.au)/3*b.xl) (by exact_mod_cast dn)
    push_cast at H'; exact H'
  have denp := (show 0<T*a*W by positivity).trans_le de
  have frac : V/(M.re+a*Q.re)≤H/T := (div_le_div_iff₀ denp tp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hV tp.le,mul_le_mul_of_nonneg_right de h0])
  have ft := finite_gaussian_far_bound M Q hp hr cp
  have tail : V*‖∫u in Ioi a,F u‖≤(H/T)*E := by
    apply (mul_le_mul_of_nonneg_left ft vp).trans
    rw [show V*(Real.exp (-a*M.re-Q.re*a^2/2)/(M.re+a*Q.re))=V/(M.re+a*Q.re)*Real.exp (-a*M.re-Q.re*a^2/2) by ring]
    exact mul_le_mul frac E' (Real.exp_nonneg _) (by positivity)
  have ex : Real.exp (1-a)≤(68/25)/(1+L) := by
    rw [Real.exp_sub]; apply div_le_div₀ (by positivity) (show Real.exp 1≤68/25 by linarith [Real.exp_one_lt_d9])
      (by dsimp only [L]; linarith only [aL]) (by linarith only [Real.add_one_le_exp a,al])
  have pv : V≤((m:ℝ)+1)*(a*H) := by
    nlinarith only [hV,mul_le_mul_of_nonneg_right (hm.trans (by linarith : (m:ℝ)≤m+1)) (mul_nonneg hp.le h0)]
  have prim : V*‖∫u in (0:ℝ)..a,B u‖≤H*(A^2*(68/25)/(1+L)) := by
    have pr := hprim.trans (mul_le_mul_of_nonneg_left ex hp.le)
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,B u‖≤a*((68/25)/(1+L)) at pr
    let c := (68/25)/(1+L)
    have ef : 0≤c := by dsimp only [c,L]; positivity
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,B u‖≤a*c at pr
    rw [mul_div_assoc]
    change _≤H*(A^2*c)
    have pp : a^2≤A^2 := pow_le_pow_left₀ hp.le au 2
    nlinarith only [mul_le_mul_of_nonneg_right pv (norm_nonneg (∫u in (0:ℝ)..a,B u)),mul_le_mul_of_nonneg_left pr (mul_nonneg hp.le h0),
      mul_le_mul_of_nonneg_right pp (mul_nonneg h0 ef)]
  have tri := wide_gaussian_triangle B F cB cF iF (a:=a) (h:=a) hp.le
  simp only [intervalIntegral.integral_same,norm_zero,add_zero] at tri
  change V*‖∫u in Ioi 0,F u‖≤_
  calc _ ≤ (V*‖∫u in (0:ℝ)..a,B u‖+V*‖∫u in (0:ℝ)..a,B u-F u‖)+V*‖∫u in Ioi a,F u‖ := by simpa only [mul_add] using mul_le_mul_of_nonneg_left tri vp
       _ ≤ _ := (add_le_add (add_le_add prim err) tail).trans_eq (by dsimp only [cost,H,A,L,T,E,P,Z]; push_cast; ring)
end Borcea.InnerTwentyPanels
