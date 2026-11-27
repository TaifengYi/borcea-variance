import Borcea.EndpointScaledWindow

namespace Borcea
open BorceaVariance MeasureTheory

theorem EndpointViolation.moderate_end_gain_at {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {N R l w d E : ℝ} (hN : N≤(m:ℝ)) (hNp : 0≤N) (hroot : R≤Real.sqrt ((m:ℝ)+1)) (hRp : 0<R) (hal : l≤a) (hw : 0≤w) (dp : 0<d) (ep : 0≤E)
    (gap : d≤N*(5*l/6-w)) (big : 1≤E*R*d) (small : 33/10≤E*R*Real.exp ((N+1)*w^2/8))
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    ‖originProduct (reciprocalFamily a ζ) a 1‖ ≤ E := by
  let q := reciprocalFamily a ζ
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let F := ‖originProduct q a 1‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  let X := Real.sqrt ((m:ℝ)+1)
  have mr := hN
  have hk : R≤X := hroot
  have xp : 0<X := hRp.trans_le hk
  have hm0 : 0<m := by omega
  have hf j : 1<‖(a:ℂ)-ζ j‖ := by
    have s : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots s)
  have hD : 1≤D := Finset.one_le_prod fun j _=>(hf j).le
  have Dp := zero_lt_one.trans_le hD
  have fp : 0≤F := norm_nonneg _
  change F≤E
  by_cases large : d≤D
  · have H := v.sharp_end_determinant (by omega) ζ hζ
    change F*(X*D)≤1 at H
    have k := mul_le_mul hk large dp.le xp.le
    apply (mul_le_mul_iff_left₀ (mul_pos hRp dp)).mp
    nlinarith only [H,big,mul_le_mul_of_nonneg_left k fp]
  have rad := v.real_drift_radial_defect hm0 ζ hζ
  change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at rad
  have ss := (secondMoment_reciprocal_lt_one hm0 a ζ hf).le
  have md := moderate.trans (mul_le_of_le_one_right v.radius_pos.le ss)
  have pos : 0≤5*l/6-w := by by_contra! h; linarith only [gap,dp,mul_nonpos_of_nonneg_of_nonpos hNp h.le]
  have lower : w≤ω := by
    by_contra! h
    have step : (m:ℝ)*(5*l/6-w)<(m:ℝ)*(a-(mean q).re-ω) :=
      mul_lt_mul_of_pos_left (by linarith only [hal,h,md]) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right mr pos,gap,step,rad,inv_nonneg.mpr Dp.le,le_of_not_ge large]
  have H := v.median_derivative_radial_cap hm ζ hζ hw lower
  change F*(X*D)≤33/10*Real.exp (-((m:ℝ)+1)*w^2/8) at H
  have hi : -((m:ℝ)+1)*w^2/8≤-((N+1)*w^2/8) := by
    nlinarith only [mul_le_mul_of_nonneg_right mr (sq_nonneg w)]
  have hh := H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) (by norm_num))
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hh
  have xk : R≤X*D := hk.trans (le_mul_of_one_le_right xp.le hD)
  apply (mul_le_mul_iff_left₀ (mul_pos hRp (Real.exp_pos ((N+1)*w^2/8)))).mp
  nlinarith only [hh,small,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xk fp) (Real.exp_pos ((N+1)*w^2/8)).le]

theorem EndpointViolation.moderate_primitive_gain_at {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {N l w d : ℝ} (hN : N≤(m:ℝ)) (hNp : 0≤N) (hal : l≤a) (hw : 0≤w) (dp : 0<d) (gap : d≤N*(5*l/6-w))
    (small : d≤Real.exp ((N+1)*w^2/4))
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    a*‖jointProduct (fun k=>z (i.succAbove k)) q‖ ≤ 1/d := by
  intro q
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let P := ∏j,‖z j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have mp := hN
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hf j : 1≤‖(a:ℂ)-ζ j‖ := by
    have h : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots h)).le
  have hD : 1≤D := Finset.one_le_prod fun j _ => hf j
  have Dp := zero_lt_one.trans_le hD
  have pn : 0≤P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have ωn : 0≤ω := by dsimp [ω];positivity
  have R := radial_product_exponential (by omega : 0<m+1) (fun j=>‖z j‖) (fun _=>norm_nonneg _) v.total
  push_cast at R
  change P^2≤Real.exp (-((m:ℝ)+1)*ω^2/2) at R
  have pcap : P≤Real.exp (-(((m:ℝ)+1)*ω^2/4)) := by
    apply (sq_le_sq₀ pn (Real.exp_pos _).le).mp
    rw [←Real.exp_nat_mul]
    exact R.trans_eq (congrArg Real.exp (by push_cast;ring))
  have pone : P≤1 := by
    apply pcap.trans (Real.exp_le_one_iff.mpr _)
    nlinarith only [mul_nonneg (by positivity : 0≤(m:ℝ)+1) (sq_nonneg ω)]
  have inv : ∏j,‖q j‖=D⁻¹ := by simp [q,D,reciprocalFamily,Finset.prod_inv_distrib]
  have eq : a*‖jointProduct (fun k=>z (i.succAbove k)) q‖ = P/D := by
    rw [div_eq_mul_inv,←inv]
    dsimp only [P]
    rw [Fin.prod_univ_succAbove (fun j=>‖z j‖) i,v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hp.le]
    simp only [jointProduct,norm_mul,norm_prod];ring
  rw [eq]
  apply (div_le_div_iff₀ Dp dp).mpr
  by_cases large : d≤D
  · nlinarith only [mul_le_mul_of_nonneg_right pone dp.le,large]
  have radial := v.real_drift_radial_defect hm0 ζ hζ
  change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at radial
  have ss : secondMoment q≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ (fun j=>by
    have h : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots h))).le
  change 6*(mean q).re≤a*secondMoment q at moderate
  have md : 6*(mean q).re≤a := moderate.trans (mul_le_of_le_one_right hp.le ss)
  have gap0 : 0≤5*l/6-w := by by_contra! h; linarith only [gap,dp,mul_nonpos_of_nonneg_of_nonpos hNp h.le]
  have lower : w≤ω := by
    by_contra! h
    have mf : (m:ℝ)*(5*l/6-w)<(m:ℝ)*(a-(mean q).re-ω) :=
      mul_lt_mul_of_pos_left (by linarith only [hal,h,md]) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right mp gap0,gap,mf,radial,inv_nonneg.mpr Dp.le,le_of_not_ge large]
  have expo : (N+1)*w^2/4≤((m:ℝ)+1)*ω^2/4 := by
    nlinarith only [mul_le_mul (show N+1≤m+1 by linarith only [mp]) (pow_le_pow_left₀ hw lower 2)
      (sq_nonneg w) (by positivity : 0≤(m:ℝ)+1)]
  have ed := small.trans (Real.exp_le_exp.mpr expo)
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at pcap
  nlinarith only [pcap,hD,mul_le_mul_of_nonneg_left ed pn]

theorem EndpointViolation.scaled_window_boundaries {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {en inv : ℚ} (enCap : ‖originProduct (reciprocalFamily a ζ) a 1‖≤(en:ℝ))
    (jointCap : a*‖jointProduct (fun k=>z (i.succAbove k)) (reciprocalFamily a ζ)‖≤(inv:ℝ)) (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    ScaledDrift.Window.Boundaries a (reciprocalFamily a ζ) en inv := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let V := Real.sqrt W+‖M‖
  let J := jointProduct (fun k=>z (i.succAbove k)) q
  have hp := v.radius_pos
  have hn : (299:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have e := enCap
  change ‖originProduct q a 1‖≤(en:ℝ) at e
  have joint := jointCap
  change a*‖J‖≤(inv:ℝ) at joint
  obtain ⟨wm,_,_,_,_,_,size⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤m at wm
  change a*‖M‖^2≤2*(m:ℝ)*M.re at size
  have mr : M=(m:ℂ)*mean q := sum_eq_card_mul_mean hm0 q
  have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  have ss : 6*M.re≤a*W := by
    change 6*(mean q).re≤a*secondMoment q at scale
    rw [mr,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,ww]
    linarith only [mul_le_mul_of_nonneg_left scale mp.le]
  have nm : ‖M‖≤578/1000*(m:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [size,mul_le_mul_of_nonneg_left ss mp.le,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left wm hp.le) mp.le,mul_nonneg hp.le (sq_nonneg (m:ℝ))]
  have nmean : ‖mean q‖≤578/1000 := by
    rw [mr,norm_mul,Complex.norm_natCast] at nm
    apply (mul_le_mul_iff_left₀ mp).mp
    linarith only [nm]
  have core : ‖(a:ℂ)*mean q*J‖≤578/1000*(inv:ℝ) := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    nlinarith only [mul_le_mul nmean joint (mul_nonneg hp.le (norm_nonneg J)) (by norm_num)]
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ) core
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*(∫t in (0:ℝ)..1,originProduct q a t))
  refine ⟨e,?_,?_⟩
  · rw [←compact_rescale_majorant]
    nlinarith only [h,h₂,e,hJ,mul_le_mul_of_nonneg_right hrat ((norm_nonneg _).trans core),originRemainder_norm_le_direct_integral q a]
  · have p := v.scaled_primitive_eq_joint ζ hζ
    change ((m:ℝ)+1)*‖∫u in (0:ℝ)..a,originProduct q 1 u‖=a*‖J‖ at p
    have wm0 : 0≤W := Finset.sum_nonneg fun _ _=>sq_nonneg _
    have x : Real.sqrt W≤6/100*(m:ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by
      nlinarith only [wm,mul_le_mul_of_nonneg_right hn mp.le])
    have vsmall : Real.sqrt W+‖M‖≤638/1000*((m:ℝ)+1) := by linarith only [x,nm]
    have bound := mul_le_mul_of_nonneg_right vsmall (norm_nonneg (∫u in (0:ℝ)..a,originProduct q 1 u))
    nlinarith only [bound,congrArg (fun z:ℝ=>638/1000*z) p,joint]


end Borcea
