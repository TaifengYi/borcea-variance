import Borcea.EndpointMedianShift
import Borcea.EndpointTenthRadialFock

namespace Borcea
open Polynomial Metric
open scoped ComplexConjugate

private theorem log_below_unit_quadratic {x : ℝ} (hp : 0<x) (hx : x≤1) :
    Real.log x ≤ x-1-(x-1)^2/2 := by
  let F (t : ℝ) := Real.log t-(t-1)+(t-1)^2/2
  have hd (t : ℝ) (ht : 0<t) : HasDerivAt F ((t-1)^2/t) t := by
    have h := (hasDerivAt_id t).sub_const 1
    convert ((Real.hasDerivAt_log ht.ne').sub h).add ((h.pow 2).div_const 2) using 1 <;>
      first | rfl | (dsimp [F];field_simp;ring)
  have hm : MonotoneOn F (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
      (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have htp : 0<t := interior_subset ht
    rw [(hd t htp).deriv];positivity
  have h := hm hp (show (1:ℝ)∈Set.Ioi 0 by norm_num) hx
  simp [F] at h
  linarith

/-- The factor estimate with radial loss and quadratic displacement coefficient 13/25. -/
theorem median_shift_factor_fifty_two {R S d x : ℝ} (hR : 0≤R) (hS : 0≤S)
    (hd : 0≤d) (hd1 : d≤1/10) (hx : |x|≤1)
    (hsq : S^2=R^2-2*d*R*x+d^2) (htri : S≤R+d) :
    S≤Real.exp (R-1-d*x+13/25*d^2-(Real.sqrt R-1)^2/2) := by
  let t := Real.sqrt R
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht2 : t^2=R := Real.sq_sqrt hR
  have hdx := mul_le_of_le_one_right hd (abs_le.mp hx).2
  by_cases hs : R≤1/4
  · have ht1 : t≤1/2 := by nlinarith only [ht2,hs,sq_nonneg (t-1/2),ht]
    have hRt : 2*R≤t := by nlinarith only [ht2,mul_nonneg ht (sub_nonneg.mpr ht1)]
    have he : 5/2*R-8/5≤R-1-d*x+13/25*d^2-(t-1)^2/2 := by
      nlinarith only [ht2,hRt,hd1,hdx,sq_nonneg d]
    apply htri.trans (le_trans _ (Real.exp_le_exp.mpr he))
    have h := Real.add_one_le_exp (5/2*R-3/5)
    have h275 : Real.exp 1≤11/4 := by linarith [Real.exp_one_lt_d9]
    have H : (R+d)*Real.exp 1≤Real.exp (5/2*R-3/5) := by
      nlinarith only [h,mul_le_mul_of_nonneg_left h275 (add_nonneg hR hd),hs,hd1]
    rw [show 5/2*R-8/5=(5/2*R-3/5)-1 by ring,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
    exact H
  have hRp : 0<R := by linarith
  have htp : 0<t := Real.sqrt_pos.mpr hRp
  by_cases hz : S=0
  · rw [hz]; positivity
  have hSp : 0<S := lt_of_le_of_ne hS (Ne.symm hz)
  apply (Real.log_le_iff_le_exp hSp).mp
  have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hSp) hRp)
  rw [Real.log_div (sq_pos_of_pos hSp).ne' hRp.ne',Real.log_pow,
    show S^2/R=R-2*d*x+d^2/R by rw [hsq];field_simp] at hlog
  have hlogR : Real.log R=2*Real.log t := by rw [←ht2,Real.log_pow];norm_num
  change Real.log S≤R-1-d*x+13/25*d^2-(t-1)^2/2
  by_cases ht1 : t≤1
  · have hlogt := log_below_unit_quadratic htp ht1
    have hd2 := pow_le_pow_left₀ hd hd1 2
    have hfrac : d^2/R≤(26/25)*d^2+(1-t)^2 := by
      by_cases h08 : t≤4/5
      · have hdiv : d^2/R≤1/25 := (div_le_iff₀ hRp).mpr (by linarith only [hs,hd2])
        nlinarith only [hdiv,sq_nonneg d,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/5)
          (show 1/5≤1-t by linarith) 2]
      · have htR : 2≤4*R := by
          nlinarith only [ht2,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) (le_of_not_ge h08) 2]
        have hinv : 1/R-1≤4*(1-t) := by
          rw [sub_le_iff_le_add,div_le_iff₀ hRp]
          nlinarith only [ht2,mul_le_mul_of_nonneg_right (show 1+t≤4*R by linarith) (sub_nonneg.mpr ht1)]
        have H := mul_le_mul_of_nonneg_right hinv (sq_nonneg d)
        have hd4 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg d)
        rw [show d^2/R=(1/R)*d^2 by ring]
        nlinarith only [H,hd4,sq_nonneg ((1-t)-2*d^2)]
    nlinarith only [hlog,hlogR,hlogt,hfrac,ht2]
  · have hlogt := Real.log_le_sub_one_of_pos htp
    have hR1 : 1≤R := by
      nlinarith only [ht2,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (le_of_not_ge ht1) 2]
    have hfrac : d^2/R≤d^2 := (div_le_iff₀ hRp).mpr (le_mul_of_one_le_right (sq_nonneg d) hR1)
    nlinarith only [hlog,hlogR,hlogt,hfrac,ht2,sq_nonneg (t-1),sq_nonneg d]

theorem median_shift_fifty_two_factors {n : ℕ} (z : Fin n → ℂ)
    (hmed : ∀ c : ℂ, (∑ j,‖z j‖) ≤ ∑ j,dist (z j) c)
    {ε : ℝ} (he : 0≤ε) (he1 : ε≤1/10) :
    ∃ x : Fin n → ℝ, (∀ j, |x j|≤1) ∧ (∑ j,x j)=0 ∧
      ∀ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp
        (‖z j‖-1-ε*x j+13/25*ε^2-(Real.sqrt ‖z j‖-1)^2/2) := by
  obtain ⟨x,hx,hproj,hxs⟩ := median_directions z (fun c => by simpa only [dist_eq_norm] using hmed c)
  have hpt j : ‖(ε:ℂ)-z j‖ ≤ Real.exp (‖z j‖-1-ε*x j+13/25*ε^2-(Real.sqrt ‖z j‖-1)^2/2) := by
    apply median_shift_factor_fifty_two (norm_nonneg _) (norm_nonneg _) he he1 (hx j) _ _
    · have hrex : (z j).re=‖z j‖*x j := by
        by_cases hz : z j=0
        · simp [hz]
        · rw [hproj j hz]; field_simp
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub]
      have hid : ‖z j‖^2=(z j).re^2+(z j).im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
      nlinarith only [hid,congrArg (fun y : ℝ => ε*y) hrex]
    · simpa only [Complex.norm_real,Real.norm_of_nonneg he,add_comm] using norm_sub_le (ε:ℂ) (z j)
  exact ⟨x,hx,hxs,hpt⟩

theorem median_shift_fifty_two_exp {n : ℕ} (hn : 0<n) (z : Fin n → ℂ)
    (ht : ∑ j, ‖z j‖ = n) (hmed : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    {ε ω : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1/10) (hω : 0 ≤ ω)
    (hdev : ω ≤ (∑ j, |‖z j‖-1|)/(n:ℝ)) :
    ∏ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp ((n:ℝ)*(13/25*ε^2-ω^2/8)) := by
  obtain ⟨x,_,hxs,hpt⟩ := median_shift_fifty_two_factors z hmed he he1
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => norm_nonneg ((ε:ℂ)-z j)) (fun j _ => hpt j)
  rw [←Real.exp_sum] at h
  apply h.trans (Real.exp_le_exp.mpr _)
  have hr := radial_sqrt_deficit hn (fun j => ‖z j‖) (fun j => norm_nonneg _) ht
  have hω' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω hdev 2) (Nat.cast_nonneg n)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,ht,hxs,mul_zero,sub_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] 
  linarith only [hr,hω']

theorem median_radial_gaussian_disk_fifty_two {n : ℕ} (hn : 0<n) (z : Fin n→ℂ)
    (hs : ∑j, ‖z j‖=n) (hm : ∀ c : ℂ, (∑j, ‖z j‖)≤∑j,dist (z j) c)
    {ω : ℝ} (hω : 0≤ω) (hΩ : ω≤(∑j, |‖z j‖-1|)/(n:ℝ))
    (w : ℂ) (hw : ‖w‖≤1/10) :
    ‖(rootPoly z).eval w‖≤Real.exp ((n:ℝ)*(13/25*‖w‖^2-ω^2/8)) := by
  obtain ⟨u,hu,huw⟩ := exists_rotating_unit w
  let y j := u*z j
  have hune : u≠0 := by intro he; simp [he] at hu
  have hy j : ‖y j‖=‖z j‖ := by simp [y,hu]
  have hd (j) (c : ℂ) : ‖y j-c‖=dist (z j) (c/u) := by
    rw [show y j-c=u*(z j-c/u) by dsimp [y]; field_simp,norm_mul,hu,one_mul,dist_eq_norm]
  have h := median_shift_fifty_two_exp hn y (by simpa only [hy] using hs)
    (fun c=>by simpa only [hy,hd,dist_eq_norm] using hm (c/u)) (norm_nonneg w) hw hω
    (by simpa only [hy] using hΩ)
  have hid j : ‖(‖w‖:ℂ)-y j‖=‖w-z j‖ := by
    rw [←huw,show u*w-y j=u*(w-z j) by dsimp [y]; ring,norm_mul,hu,one_mul]
  simpa only [hid,rootPoly,eval_prod,eval_sub,eval_X,eval_C,norm_prod] using h

/-- Signed derivative probe retaining the negative radial dispersion term
throughout the disk centered on the integration path. -/
theorem median_radial_gaussian_derivative_fifty_two {n : ℕ} (hn : 0<n) (z : Fin n→ℂ)
    (hs : ∑j, ‖z j‖=n) (hm : ∀ c : ℂ, (∑j, ‖z j‖)≤∑j,dist (z j) c)
    {ω : ℝ} (hω : 0≤ω) (hΩ : ω≤(∑j, |‖z j‖-1|)/(n:ℝ))
    (w A B : ℂ) {r : ℝ} (hr : 0<r) (hwr : ‖w‖+r≤1/10) :
    ‖A*(rootPoly z).eval w+B*(rootPoly z).derivative.eval w‖≤
      Real.exp ((n:ℝ)*(13/25*(‖w‖^2+r^2)-ω^2/8)) *
        probePick ‖A+B*((26/25)*(n:ℂ)*conj w)‖ (‖B‖/r) := by
  apply tilted_polynomial_probe (rootPoly z) w ((26/25)*(n:ℂ)*conj w) A B (Real.exp_pos _) hr
  intro t ht
  have ht' : ‖t‖<r := by simpa using (mem_ball.mp ht)
  have hwt := (norm_add_le w t).trans ((add_le_add_right ht'.le _).trans hwr)
  have h := median_radial_gaussian_disk_fifty_two hn z hs hm hω hΩ (w+t) hwt
  rw [norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  have hid : ‖w+t‖^2 = ‖w‖^2+‖t‖^2+2*(conj w*t).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  rw [hid]
  have hr4 : (-((26/25)*(n:ℂ)*conj w*t)).re= -(26/25)*(n:ℝ)*(conj w*t).re := by
    rw [show (26/25)*(n:ℂ)*conj w*t=((((26/25)*(n:ℝ)):ℝ):ℂ)*(conj w*t) by push_cast; ring]
    simp only [Complex.neg_re,Complex.mul_re (↑((26/25)*(n:ℝ)):ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hr4]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht'.le 2)
    (Nat.cast_nonneg (α:=ℝ) n)]

end Borcea
