import Borcea.EndpointRadialGaussianSharp
import Borcea.EndpointFockExp

namespace Borcea
open Polynomial Metric

private theorem log_upper_tangent_quadratic {t : ℝ} (ht : 1≤t) :
    Real.log t≤t-1-(t-1)^2/(2*t) := by
  let F (u : ℝ) := u-1-(u-1)^2/(2*u)-Real.log u
  have hd (u : ℝ) (hu : 0<u) : HasDerivAt F ((u-1)^2/(2*u^2)) u := by
    have H := (hasDerivAt_id u).sub_const 1
    convert ((H.sub ((H.pow 2).div ((hasDerivAt_id u).const_mul 2) (by positivity))).sub
      (Real.hasDerivAt_log hu.ne')) using 1 <;> first | rfl | (dsimp [F];field_simp;ring)
  have hmon : MonotoneOn F (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
      (fun u hu=>(hd u hu).continuousAt.continuousWithinAt)
      (fun u hu=>(hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu0 : 0<u := interior_subset hu
    rw [(hd u hu0).deriv];positivity
  have H := hmon (show (1:ℝ)∈Set.Ioi 0 by norm_num) (zero_lt_one.trans_le ht) ht
  simp [F] at H
  linarith

private theorem small_radius_atom {t S d x : ℝ} (ht : 0≤t) (ht1 : t≤45/100)
    (hS : 0≤S) (hd : 0≤d) (hd1 : d≤3/25) (hx : |x|≤1)
    (hsq : S^2=(t^2)^2-2*d*t^2*x+d^2) (htri : S≤t^2+d) :
    S≤Real.exp (t^2-1-d*x+3/5*d^2-9/10*(t-1)^2) := by
  have row (l h : ℚ) (hl : 0≤(l:ℝ)) (hlo : (l:ℝ)≤t) (hhi : t≤h) (hu : (h:ℝ)≤1)
      (hL : -(2*(l^2-1-9/10*(1-l)^2))<1024)
      (hD : -(2*(l^2-1-9/10*(1-l)^2-3/25))<1024)
      (h₁ : (h^2+3/25)^2*FockArithmetic.expUp (-(2*(l^2-1-9/10*(1-l)^2)))≤1)
      (h₂ : (h^4+(3/25)^2)*FockArithmetic.expUp (-(2*(l^2-1-9/10*(1-l)^2-3/25)))≤1) :
      S≤Real.exp (t^2-1-d*x+3/5*d^2-9/10*(t-1)^2) := by
    have tas := pow_le_pow_left₀ hl hlo 2
    have that := pow_le_pow_left₀ ht hhi 2
    have td := pow_le_pow_left₀ (show 0≤1-t by linarith only [hhi,hu]) (sub_le_sub_left hlo 1) 2
    let G := t^2-1-d*x+3/5*d^2-9/10*(t-1)^2
    have solve (u v : ℚ) (hv : S^2≤(v:ℝ)) (hg : (u:ℝ)≤2*G) (he : -u<1024)
        (hc : v*FockArithmetic.expUp (-u)≤1) : S≤Real.exp G := by
      apply (sq_le_sq₀ hS (Real.exp_pos _).le).mp
      rw [←Real.exp_nat_mul]
      norm_num
      have hz : Real.exp (-(u:ℝ))≤(FockArithmetic.expUp (-u):ℝ) := by
        simpa using FockArithmetic.expUp_sound (-u) he
      have H := mul_le_mul hv hz (Real.exp_pos _).le ((sq_nonneg S).trans hv)
      have H' : S^2≤1/Real.exp (-(u:ℝ)) := (le_div_iff₀ (Real.exp_pos _)).mpr
        (H.trans (by exact_mod_cast hc))
      rw [one_div,←Real.exp_neg,neg_neg] at H'
      exact H'.trans (Real.exp_le_exp.mpr hg)
    by_cases hneg : x≤0
    · apply solve (2*(l^2-1-9/10*(1-l)^2)) ((h^2+3/25)^2) _ _ hL h₁
      · push_cast;exact pow_le_pow_left₀ hS (htri.trans (add_le_add that hd1)) 2
      · dsimp only [G];push_cast
        nlinarith only [tas,td,mul_nonpos_of_nonneg_of_nonpos hd hneg,sq_nonneg d]
    · apply solve (2*(l^2-1-9/10*(1-l)^2-3/25)) (h^4+(3/25)^2) _ _ hD h₂
      · push_cast
        nlinarith only [hsq,pow_le_pow_left₀ ht hhi 4,pow_le_pow_left₀ hd hd1 2,
          mul_nonneg (mul_nonneg hd (sq_nonneg t)) (le_of_not_ge hneg)]
      · dsimp only [G];push_cast
        nlinarith only [tas,td,mul_le_of_le_one_right hd (abs_le.mp hx).2,hd1,sq_nonneg d]
  by_cases h0 : t≤(17/100)
  · exact row 0 (17/100) (by norm_num) (by simpa using ht) (by simpa using h0) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  by_cases h1 : t≤(28/100)
  · exact row (17/100) (28/100) (by norm_num) (by push_cast;exact le_of_not_ge h0) (by push_cast;exact h1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  by_cases h2 : t≤(35/100)
  · exact row (28/100) (35/100) (by norm_num) (by push_cast;exact le_of_not_ge h1) (by push_cast;exact h2) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  by_cases h3 : t≤(40/100)
  · exact row (35/100) (40/100) (by norm_num) (by push_cast;exact le_of_not_ge h2) (by push_cast;exact h3) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  by_cases h4 : t≤(43/100)
  · exact row (40/100) (43/100) (by norm_num) (by push_cast;exact le_of_not_ge h3) (by push_cast;exact h4) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  exact row (43/100) (45/100) (by norm_num) (by push_cast;exact le_of_not_ge h4) (by push_cast;exact ht1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem medium_radius_fraction {t d : ℝ} (ht : 45/100≤t) (ht1 : t≤1)
    (hd : 0≤d) (hd1 : d≤3/25) : d^2/(t^2)≤6/5*d^2+(1-t)^2/5 := by
  have ht0 : 0<t := by linarith only [ht]
  have row (l h : ℝ) (hl : 0≤l) (hlo : l≤t) (hhi : t≤h) (hu : h≤1)
      (budget : (3/25)^2*(1-6/5*l^2)≤l^2*(1-h)^2/5) :
      d^2/(t^2)≤6/5*d^2+(1-t)^2/5 := by
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
    by_cases hneg : 1-6/5*t^2≤0
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hneg,mul_nonneg (sq_nonneg t) (sq_nonneg (1-t))]
    have hpos := le_of_not_ge hneg
    have hf : 1-6/5*t^2≤1-6/5*l^2 := by nlinarith only [pow_le_pow_left₀ hl hlo 2]
    have hb := mul_le_mul (pow_le_pow_left₀ hd hd1 2) hf hpos (sq_nonneg (3/25:ℝ))
    have hs := mul_le_mul (pow_le_pow_left₀ hl hlo 2) (pow_le_pow_left₀ (sub_nonneg.mpr hu)
      (sub_le_sub_left hhi 1) 2) (sq_nonneg (1-h)) (sq_nonneg t)
    nlinarith only [hb,budget,hs]
  by_cases h0 : t≤(48/100)
  · exact row (45/100) (48/100) (by norm_num) ht h0 (by norm_num) (by norm_num)
  by_cases h1 : t≤(52/100)
  · exact row (48/100) (52/100) (by norm_num) (le_of_not_ge h0) h1 (by norm_num) (by norm_num)
  by_cases h2 : t≤(57/100)
  · exact row (52/100) (57/100) (by norm_num) (le_of_not_ge h1) h2 (by norm_num) (by norm_num)
  by_cases h3 : t≤(63/100)
  · exact row (57/100) (63/100) (by norm_num) (le_of_not_ge h2) h3 (by norm_num) (by norm_num)
  by_cases h4 : t≤(69/100)
  · exact row (63/100) (69/100) (by norm_num) (le_of_not_ge h3) h4 (by norm_num) (by norm_num)
  by_cases h5 : t≤(74/100)
  · exact row (69/100) (74/100) (by norm_num) (le_of_not_ge h4) h5 (by norm_num) (by norm_num)
  by_cases h6 : t≤(78/100)
  · exact row (74/100) (78/100) (by norm_num) (le_of_not_ge h5) h6 (by norm_num) (by norm_num)
  by_cases h7 : t≤(82/100)
  · exact row (78/100) (82/100) (by norm_num) (le_of_not_ge h6) h7 (by norm_num) (by norm_num)
  by_cases h8 : t≤(85/100)
  · exact row (82/100) (85/100) (by norm_num) (le_of_not_ge h7) h8 (by norm_num) (by norm_num)
  by_cases h9 : t≤(88/100)
  · exact row (85/100) (88/100) (by norm_num) (le_of_not_ge h8) h9 (by norm_num) (by norm_num)
  by_cases h10 : t≤(91/100)
  · exact row (88/100) (91/100) (by norm_num) (le_of_not_ge h9) h10 (by norm_num) (by norm_num)
  by_cases h11 : t≤(97/100)
  · exact row (91/100) (97/100) (by norm_num) (le_of_not_ge h10) h11 (by norm_num) (by norm_num)
  exact row (97/100) 1 (by norm_num) (le_of_not_ge h11) ht1 (by norm_num) (by norm_num)

private theorem below_unit_log {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    Real.log t≤t-1-(t-1)^2/2 := by
  let F (u : ℝ) := Real.log u-(u-1)+(u-1)^2/2
  have hd (u : ℝ) (hu : 0<u) : HasDerivAt F ((u-1)^2/u) u := by
    have h := (hasDerivAt_id u).sub_const 1
    convert ((Real.hasDerivAt_log hu.ne').sub h).add ((h.pow 2).div_const 2) using 1 <;>
      first | rfl | (dsimp [F];field_simp;ring)
  have hm : MonotoneOn F (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
      (fun u hu=>(hd u hu).continuousAt.continuousWithinAt)
      (fun u hu=>(hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu0 : 0<u := interior_subset hu
    rw [(hd u hu0).deriv];positivity
  have H := hm ht (show (1:ℝ)∈Set.Ioi 0 by norm_num) ht1
  simp [F] at H
  linarith

private theorem exterior_radius_atom {t S d x : ℝ} (ht : 5/4≤t) (hS : 0<S)
    (hd : 0≤d) (hd1 : d≤3/25) (hx : |x|≤1)
    (hsq : S^2=(t^2)^2-2*d*t^2*x+d^2) :
    Real.log S≤t^2-1-d*x+3/5*d^2-9/10*(t-1)^2 := by
  let V := t^2-d
  let v := Real.sqrt V
  have ht0 : 0<t := by linarith only [ht]
  have hV : t≤V := by dsimp only [V];nlinarith only [ht,hd1,sq_nonneg (t-5/4)]
  have hV0 := ht0.trans_le hV
  have vv : v^2=V := Real.sq_sqrt hV0.le
  have v0 : 0<v := Real.sqrt_pos.mpr hV0
  have v1 : 1≤v := (Real.le_sqrt (by norm_num) hV0.le).mpr (by linarith only [ht,hV])
  have vt : v≤t := (Real.sqrt_le_left ht0.le).mpr (by dsimp [V];linarith only [hd])
  have δ : t-v≤3/50 := by
    have h := mul_nonneg (show 0≤t+v-2 by linarith only [ht,v1]) (sub_nonneg.mpr vt)
    dsimp only [V] at vv
    nlinarith only [h,vv,hd1]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hS) (sq_pos_of_pos hV0))
  rw [Real.log_div (sq_pos_of_pos hS).ne' (sq_pos_of_pos hV0).ne',Real.log_pow,Real.log_pow] at hlog
  have hδ : S^2/V^2-1≤2*d*(1-x) := by
    rw [sub_le_iff_le_add,div_le_iff₀ (sq_pos_of_pos hV0)]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hV 2)
      (show 0≤2*d*(1-x) by positivity [sub_nonneg.mpr (abs_le.mp hx).2])
    dsimp only [V] at h ⊢
    nlinarith only [h,hsq]
  have hlogV : Real.log V=2*Real.log v := by rw [←vv,Real.log_pow];norm_num
  have hbase := log_upper_tangent_quadratic v1
  have hdef : 9/10*(t-1)^2≤(v-1)^2+(v-1)^2/v := by
    have row (c k : ℝ) (hc : 0≤c) (hk : 0≤k) (low : c*(t-1)≤v-1)
        (ratio : k*v≤1) (num : 9/10≤(1+k)*c^2) :
        9/10*(t-1)^2≤(v-1)^2+(v-1)^2/v := by
      have h₁ := pow_le_pow_left₀ (mul_nonneg hc (by linarith only [ht])) low 2
      have h₂ : k*(v-1)^2≤(v-1)^2/v := (le_div_iff₀ v0).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_right ratio (sq_nonneg (v-1))])
      nlinarith only [mul_le_mul_of_nonneg_right num (sq_nonneg (t-1)),h₁,h₂,
        mul_le_mul_of_nonneg_left h₁ hk]
    by_cases h : t≤3/2
    · apply row (3/4) (2/3) (by norm_num) (by norm_num) _ _ (by norm_num) <;>linarith only [ht,vt,δ,h]
    by_cases h' : t≤11/5
    · apply row (7/8) (5/11) (by norm_num) (by norm_num) _ _ (by norm_num) <;>linarith only [le_of_not_ge h,vt,δ,h']
    · apply row (19/20) 0 (by norm_num) (by norm_num) _ _ (by norm_num) <;>linarith only [le_of_not_ge h',δ]
  have hdiv : 2*((v-1)^2/(2*v))=(v-1)^2/v := by ring
  dsimp only [V] at vv
  nlinarith only [hlog,hδ,hbase,hlogV,vv,hdef,hdiv,sq_nonneg d]

theorem median_shift_factor_ninety {R S d x : ℝ} (hR : 0≤R) (hS : 0≤S)
    (hd : 0≤d) (hd1 : d≤3/25) (hx : |x|≤1)
    (hsq : S^2=R^2-2*d*R*x+d^2) (htri : S≤R+d) :
    S≤Real.exp (R-1-d*x+3/5*d^2-9/10*(Real.sqrt R-1)^2) := by
  let t := Real.sqrt R
  have ht := Real.sqrt_nonneg R
  have ht₂ : t^2=R := Real.sq_sqrt hR
  by_cases hsmall : t≤45/100
  · have H := small_radius_atom (t:=t) ht hsmall hS hd hd1 hx
      (by rw [ht₂];exact hsq) (by rw [ht₂];exact htri)
    simpa only [ht₂] using H
  by_cases hz : S=0
  · rw [hz];positivity
  have hSp := lt_of_le_of_ne hS (Ne.symm hz)
  apply (Real.log_le_iff_le_exp hSp).mp
  by_cases hext : 5/4≤t
  · simpa only [ht₂] using exterior_radius_atom (t:=t) hext hSp hd hd1 hx (by rw [ht₂];exact hsq)
  have htp : 0<t := by linarith only [le_of_not_ge hsmall]
  have hRp : 0<R := ht₂ ▸ sq_pos_of_pos htp
  have h := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hSp) hRp)
  rw [Real.log_div (sq_pos_of_pos hSp).ne' hRp.ne',Real.log_pow,
    show S^2/R=R-2*d*x+d^2/R by rw [hsq];field_simp] at h
  have hr : Real.log R=2*Real.log t := by rw [←ht₂,Real.log_pow];norm_num
  change Real.log S≤R-1-d*x+3/5*d^2-9/10*(t-1)^2
  by_cases h₁ : t≤1
  · have htq := below_unit_log htp h₁
    have hf := medium_radius_fraction (le_of_not_ge hsmall) h₁ hd hd1
    rw [ht₂] at hf
    nlinarith only [h,hr,htq,hf,ht₂]
  · have htq := log_upper_tangent_quadratic (le_of_not_ge h₁)
    have hdiv : 2/5*(t-1)^2≤(t-1)^2/(2*t) := (le_div_iff₀ (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hext) (sq_nonneg (t-1))])
    have hf : d^2/R≤d^2 := (div_le_iff₀ hRp).mpr
      (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [ht₂,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (le_of_not_ge h₁) 2]))
    nlinarith only [h,hr,htq,hdiv,hf,ht₂,sq_nonneg d]

end Borcea
