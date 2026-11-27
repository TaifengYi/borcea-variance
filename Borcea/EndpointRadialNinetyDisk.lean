import Borcea.EndpointRadialNinetyAtom

namespace Borcea
open Polynomial Metric
open scoped ComplexConjugate

theorem median_shift_ninety_factors {n : ℕ} (z : Fin n → ℂ)
    (hmed : ∀ c : ℂ, (∑ j,‖z j‖) ≤ ∑ j,dist (z j) c)
    {ε : ℝ} (he : 0≤ε) (he1 : ε≤3/25) :
    ∃ x : Fin n → ℝ, (∀ j, |x j|≤1) ∧ (∑ j,x j)=0 ∧
      ∀ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp
        (‖z j‖-1-ε*x j+3/5*ε^2-9/10*(Real.sqrt ‖z j‖-1)^2) := by
  obtain ⟨x,hx,hproj,hxs⟩ := median_directions z (fun c => by simpa only [dist_eq_norm] using hmed c)
  have hpt j : ‖(ε:ℂ)-z j‖ ≤ Real.exp (‖z j‖-1-ε*x j+3/5*ε^2-9/10*(Real.sqrt ‖z j‖-1)^2) := by
    apply median_shift_factor_ninety (norm_nonneg _) (norm_nonneg _) he he1 (hx j) _ _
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

theorem median_shift_ninety_exp {n : ℕ} (hn : 0<n) (z : Fin n → ℂ)
    (ht : ∑ j, ‖z j‖ = n) (hmed : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    {ε ω : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 3/25) (hω : 0 ≤ ω)
    (hdev : ω ≤ (∑ j, |‖z j‖-1|)/(n:ℝ)) :
    ∏ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp ((n:ℝ)*(3/5*ε^2-9/40*ω^2)) := by
  obtain ⟨x,_,hxs,hpt⟩ := median_shift_ninety_factors z hmed he he1
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => norm_nonneg ((ε:ℂ)-z j)) (fun j _ => hpt j)
  rw [←Real.exp_sum] at h
  apply h.trans (Real.exp_le_exp.mpr _)
  have hr := radial_sqrt_deficit hn (fun j => ‖z j‖) (fun j => norm_nonneg _) ht
  have hω' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω hdev 2) (Nat.cast_nonneg n)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,ht,hxs,mul_zero,sub_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] 
  linarith only [hr,hω']

theorem median_radial_gaussian_disk_ninety {n : ℕ} (hn : 0<n) (z : Fin n→ℂ)
    (hs : ∑j, ‖z j‖=n) (hm : ∀ c : ℂ, (∑j, ‖z j‖)≤∑j,dist (z j) c)
    {ω : ℝ} (hω : 0≤ω) (hΩ : ω≤(∑j, |‖z j‖-1|)/(n:ℝ))
    (w : ℂ) (hw : ‖w‖≤3/25) :
    ‖(rootPoly z).eval w‖≤Real.exp ((n:ℝ)*(3/5*‖w‖^2-9/40*ω^2)) := by
  obtain ⟨u,hu,huw⟩ := exists_rotating_unit w
  let y j := u*z j
  have hune : u≠0 := by intro he; simp [he] at hu
  have hy j : ‖y j‖=‖z j‖ := by simp [y,hu]
  have hd (j) (c : ℂ) : ‖y j-c‖=dist (z j) (c/u) := by
    rw [show y j-c=u*(z j-c/u) by dsimp [y]; field_simp,norm_mul,hu,one_mul,dist_eq_norm]
  have h := median_shift_ninety_exp hn y (by simpa only [hy] using hs)
    (fun c=>by simpa only [hy,hd,dist_eq_norm] using hm (c/u)) (norm_nonneg w) hw hω
    (by simpa only [hy] using hΩ)
  have hid j : ‖(‖w‖:ℂ)-y j‖=‖w-z j‖ := by
    rw [←huw,show u*w-y j=u*(w-z j) by dsimp [y]; ring,norm_mul,hu,one_mul]
  simpa only [hid,rootPoly,eval_prod,eval_sub,eval_X,eval_C,norm_prod] using h

/-- Signed derivative probe retaining the negative radial dispersion term
throughout the disk centered on the integration path. -/
theorem median_radial_gaussian_derivative_ninety {n : ℕ} (hn : 0<n) (z : Fin n→ℂ)
    (hs : ∑j, ‖z j‖=n) (hm : ∀ c : ℂ, (∑j, ‖z j‖)≤∑j,dist (z j) c)
    {ω : ℝ} (hω : 0≤ω) (hΩ : ω≤(∑j, |‖z j‖-1|)/(n:ℝ))
    (w A B : ℂ) {r : ℝ} (hr : 0<r) (hwr : ‖w‖+r≤3/25) :
    ‖A*(rootPoly z).eval w+B*(rootPoly z).derivative.eval w‖≤
      Real.exp ((n:ℝ)*(3/5*(‖w‖^2+r^2)-9/40*ω^2)) *
        probePick ‖A+B*((6/5)*(n:ℂ)*conj w)‖ (‖B‖/r) := by
  apply tilted_polynomial_probe (rootPoly z) w ((6/5)*(n:ℂ)*conj w) A B (Real.exp_pos _) hr
  intro t ht
  have ht' : ‖t‖<r := by simpa using (mem_ball.mp ht)
  have hwt := (norm_add_le w t).trans ((add_le_add_right ht'.le _).trans hwr)
  have h := median_radial_gaussian_disk_ninety hn z hs hm hω hΩ (w+t) hwt
  rw [norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  have hid : ‖w+t‖^2 = ‖w‖^2+‖t‖^2+2*(conj w*t).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  rw [hid]
  have hr4 : (-((6/5)*(n:ℂ)*conj w*t)).re= -(6/5)*(n:ℝ)*(conj w*t).re := by
    rw [show (6/5)*(n:ℂ)*conj w*t=((((6/5)*(n:ℝ)):ℝ):ℂ)*(conj w*t) by push_cast; ring]
    simp only [Complex.neg_re,Complex.mul_re (↑((6/5)*(n:ℝ)):ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hr4]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht'.le 2)
    (Nat.cast_nonneg (α:=ℝ) n)]

end Borcea
