import Borcea.EndpointInnerFifteenImaginary
import Borcea.EndpointBridgeLowDrift300

namespace Borcea
open BorceaVariance

theorem EndpointViolation.window_mass_nine {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    9≤a^2*(∑j,‖reciprocalFamily a ζ j‖^2) := by
  have cut := v.mass_gt_log_cut (by omega)
  rw [←hζ,v.mark_eq] at cut
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    dist_eq_norm,Nat.cast_add,Nat.cast_one] at cut
  have hid j : (‖(a:ℂ)-ζ j‖^2)⁻¹=‖reciprocalFamily a ζ j‖^2 := by simp [reciprocalFamily]
  simp only [hid] at cut
  have lh : 11/2≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(11/2)=((11:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1≤11/4 by linarith [Real.exp_one_lt_d9]) 11).trans
    exact (by norm_num : (11/4:ℝ)^11≤300^2).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 300≤m+1)) 2)
  linarith only [cut,lh]

theorem EndpointViolation.window_fifteen_mean_size {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) {l u : ℝ} (hl : 0<l)
    (hal : l≤a) (hau : a≤u) (hu : u≤3/20) :
    ‖∑j,reciprocalFamily a ζ j‖≤(m:ℝ)*(1/100+(3/5+(1+1/l)/50)*u) := by
  let q := reciprocalFamily a ζ
  let M := ∑j,q j
  let μ := mean q
  let J := ∑j,(q j).im^2
  have hm0 : 0<m := by omega
  have hp : 0<(m:ℝ) := by exact_mod_cast hm0
  have ap := v.radius_pos
  have hx := v.gaussian_reciprocal_moments hm0 ζ hζ
  have RJ := hx.2.2.2.1
  change a*J≤2*(1+a)*M.re at RJ
  have ms : M=(m:ℂ)*μ := sum_eq_card_mul_mean hm0 q
  have re : M.re=(m:ℝ)*μ.re := by rw [ms]; simp
  have rn : 0≤M.re := hx.2.2.1
  have rc : 0≤μ.re := (mul_nonneg_iff_of_pos_left hp).mp (re ▸ rn)
  change μ.re≤1/100 at hhi
  have ai : J/(m:ℝ)≤(1+1/l)/50 := by
    rw [div_le_iff₀ hp]
    apply (mul_le_mul_iff_right₀ ap).mp
    have shape : 1+a≤a*(1+1/l) := by
      have H := (le_div_iff₀ hl).mpr (by linarith only [hal] : 1*l≤a)
      linarith only [H,show a*(1+1/l)=a+a/l by ring]
    rw [re] at RJ
    nlinarith only [RJ,mul_le_mul_of_nonneg_left hhi (mul_nonneg (show (0:ℝ)≤2*(1+a) by linarith only [ap]) hp.le),
      mul_le_mul_of_nonneg_right shape hp.le]
  have d := v.fifteen_angular_imaginary_drift_le hm (hau.trans hu) ζ hζ hhi
  change |μ.im|/a≤J/(m:ℝ)+3/5 at d
  have im : |μ.im|≤(3/5+(1+1/l)/50)*u := by
    have H := (div_le_iff₀ ap).mp d
    nlinarith only [H,mul_le_mul_of_nonneg_right ai ap.le,
      mul_le_mul_of_nonneg_left hau (show 0≤3/5+(1+1/l)/50 by positivity)]
  change ‖M‖≤_
  rw [ms,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have g := Complex.norm_le_abs_re_add_abs_im μ
  rw [abs_of_nonneg rc] at g
  linarith only [g,im,hhi]

end Borcea

