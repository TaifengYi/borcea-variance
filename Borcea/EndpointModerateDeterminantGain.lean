import Borcea.EndpointBridgeRadialCauchy
import Borcea.EndpointMiddleGaussian

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Radial dispersion prices the ordinary value at zero when the marked
critical determinant is small. A large determinant gives the same gain directly. -/
theorem EndpointViolation.moderate_primitive_gain {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l w d : ℝ} (hal : l≤a) (hw : 0≤w) (dp : 0<d) (gap : d≤299*(5*l/6-w))
    (small : d≤Real.exp (300*w^2/4))
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    a*‖jointProduct (fun k=>z (i.succAbove k)) q‖ ≤ 1/d := by
  intro q
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let P := ∏j,‖z j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have mp : (299:ℝ)≤m := by exact_mod_cast hm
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
  have gap0 : 0≤5*l/6-w := by linarith only [gap,dp]
  have lower : w≤ω := by
    by_contra! h
    have mf : (m:ℝ)*(5*l/6-w)<(m:ℝ)*(a-(mean q).re-ω) :=
      mul_lt_mul_of_pos_left (by linarith only [hal,h,md]) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right mp gap0,gap,mf,radial,inv_nonneg.mpr Dp.le,le_of_not_ge large]
  have expo : 300*w^2/4≤((m:ℝ)+1)*ω^2/4 := by
    nlinarith only [mul_le_mul (show (300:ℝ)≤m+1 by linarith only [mp]) (pow_le_pow_left₀ hw lower 2)
      (sq_nonneg w) (by positivity : 0≤(m:ℝ)+1)]
  have ed := small.trans (Real.exp_le_exp.mpr expo)
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at pcap
  nlinarith only [pcap,hD,mul_le_mul_of_nonneg_left ed pn]

theorem EndpointViolation.moderate_primitive_gain_300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/10≤a)
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    a*‖jointProduct (fun k=>z (i.succAbove k)) (reciprocalFamily a ζ)‖ ≤ 1/16 := by
  apply v.moderate_primitive_gain hm ζ hζ (w:=196/1000) ha (by norm_num) (by norm_num) (by norm_num) _ moderate
  have a := Real.exp_one_gt_d9
  have h1 : (27/10:ℝ)≤Real.exp 1 := by linarith only [a]
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) h1 2
  rw [←Real.exp_nat_mul] at h2
  norm_num at h2
  have hE (x:ℝ) (h:0≤x) : 1+x+x^2/2≤Real.exp x := by
    have b := Real.sum_le_exp_of_nonneg h 3
    norm_num [Finset.sum_range_succ] at b
    linarith only [b]
  have hh := mul_le_mul h2 (hE (22/25) (by norm_num)) (by norm_num) (Real.exp_pos _).le
  rw [←Real.exp_add] at hh
  apply (by norm_num at hh; linarith only [hh] : (16:ℝ)≤Real.exp (2+22/25)).trans
  exact Real.exp_le_exp.mpr (by norm_num)

theorem EndpointViolation.moderate_primitive_gain_six_twenty_fifths {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 6/25≤a)
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    a*‖jointProduct (fun k=>z (i.succAbove k)) (reciprocalFamily a ζ)‖ ≤ 1/8 := by
  apply v.moderate_primitive_gain hm ζ hζ (w:=17/100) ha (by norm_num) (by norm_num) (by norm_num) _ moderate
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 2
  rw [←Real.exp_nat_mul] at hp
  norm_num at hp
  have he := Real.add_one_le_exp (1/10:ℝ)
  have h := mul_le_mul hp he (by norm_num) (Real.exp_pos _).le
  rw [←Real.exp_add] at h
  apply (by norm_num at h; linarith only [h] : (8:ℝ)≤Real.exp (2+1/10)).trans
  exact Real.exp_le_exp.mpr (by norm_num)

theorem EndpointViolation.moderate_primitive_gain_two_fifths {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 2/5≤a)
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    a*‖jointProduct (fun k=>z (i.succAbove k)) (reciprocalFamily a ζ)‖ ≤ 1/32 := by
  apply v.moderate_primitive_gain hm ζ hζ (w:=225/1000) ha (by norm_num) (by norm_num) (by norm_num) _ moderate
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 3
  rw [←Real.exp_nat_mul] at hp
  norm_num at hp
  have he := Real.add_one_le_exp (3/4:ℝ)
  have h := mul_le_mul hp he (by norm_num) (Real.exp_pos _).le
  rw [←Real.exp_add] at h
  apply (by norm_num at h; linarith only [h] : (32:ℝ)≤Real.exp (3+3/4)).trans
  exact Real.exp_le_exp.mpr (by norm_num)

end Borcea
