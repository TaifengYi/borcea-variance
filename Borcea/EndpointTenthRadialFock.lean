import Borcea.EndpointMedianShift
import Borcea.AngularDisk

namespace Borcea
open Polynomial Metric
open scoped ComplexConjugate

theorem median_radial_gaussian_disk {n : ℕ} (hn : 0<n) (z : Fin n→ℂ)
    (hs : ∑j, ‖z j‖=n) (hm : ∀ c : ℂ, (∑j, ‖z j‖)≤∑j,dist (z j) c)
    {ω : ℝ} (hω : 0≤ω) (hΩ : ω≤(∑j, |‖z j‖-1|)/(n:ℝ))
    (w : ℂ) (hw : ‖w‖≤1/10) :
    ‖(rootPoly z).eval w‖≤Real.exp ((n:ℝ)*(2*‖w‖^2-ω^2/8)) := by
  obtain ⟨u,hu,huw⟩ := exists_rotating_unit w
  let y j := u*z j
  have hune : u≠0 := by intro he; simp [he] at hu
  have hy j : ‖y j‖=‖z j‖ := by simp [y,hu]
  have hd (j) (c : ℂ) : ‖y j-c‖=dist (z j) (c/u) := by
    rw [show y j-c=u*(z j-c/u) by dsimp [y]; field_simp,norm_mul,hu,one_mul,dist_eq_norm]
  have h := endpoint_median_shift_exp_strong hn y (by simpa only [hy] using hs)
    (fun c=>by simpa only [hy,hd,dist_eq_norm] using hm (c/u)) (norm_nonneg w) hw hω
    (by simpa only [hy] using hΩ)
  have hid j : ‖(‖w‖:ℂ)-y j‖=‖w-z j‖ := by
    rw [←huw,show u*w-y j=u*(w-z j) by dsimp [y]; ring,norm_mul,hu,one_mul]
  simpa only [hid,rootPoly,eval_prod,eval_sub,eval_X,eval_C,norm_prod] using h

/-- Signed derivative probe retaining the negative radial dispersion term
throughout the disk centered on the integration path. -/
theorem median_radial_gaussian_derivative {n : ℕ} (hn : 0<n) (z : Fin n→ℂ)
    (hs : ∑j, ‖z j‖=n) (hm : ∀ c : ℂ, (∑j, ‖z j‖)≤∑j,dist (z j) c)
    {ω : ℝ} (hω : 0≤ω) (hΩ : ω≤(∑j, |‖z j‖-1|)/(n:ℝ))
    (w A B : ℂ) {r : ℝ} (hr : 0<r) (hwr : ‖w‖+r≤1/10) :
    ‖A*(rootPoly z).eval w+B*(rootPoly z).derivative.eval w‖≤
      Real.exp ((n:ℝ)*(2*(‖w‖^2+r^2)-ω^2/8)) *
        probePick ‖A+B*(4*(n:ℂ)*conj w)‖ (‖B‖/r) := by
  apply tilted_polynomial_probe (rootPoly z) w (4*(n:ℂ)*conj w) A B (Real.exp_pos _) hr
  intro t ht
  have ht' : ‖t‖<r := by simpa using (mem_ball.mp ht)
  have hwt := (norm_add_le w t).trans ((add_le_add_right ht'.le _).trans hwr)
  have h := median_radial_gaussian_disk hn z hs hm hω hΩ (w+t) hwt
  rw [norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  have hid : ‖w+t‖^2 = ‖w‖^2+‖t‖^2+2*(conj w*t).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  rw [hid]
  have hr4 : (-(4*(n:ℂ)*conj w*t)).re= -4*(n:ℝ)*(conj w*t).re := by
    rw [show 4*(n:ℂ)*conj w*t=(((4*(n:ℝ)):ℝ):ℂ)*(conj w*t) by push_cast; ring]
    simp only [Complex.neg_re,Complex.mul_re (↑(4*(n:ℝ)):ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hr4]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht'.le 2)
    (Nat.cast_nonneg (α:=ℝ) n)]

end Borcea




