import Borcea.EndpointWideSectorGeometry
import Mathlib.Tactic

namespace Borcea

/-- A positive linear tilt compensates for the rotation of the quadratic
coefficient when the normalized reciprocal imaginary energy is large. -/
theorem tilted_gaussian_sector_of_imaginary (c L : ℂ) {v d e : ℝ}
    (hcv : 0<c.re) (hn : ‖c‖≤1)
    (hv : 0≤v) (hsharp : (1-v^2)*|c.im|≤2*v*c.re)
    (hd : 0≤d) (he : 0≤e) (hed : e*d≤1) (hev : e*v≤1)
    (htilt : d*|L.im|≤L.re) (hangle : (1-e*d)*v≤e+d) :
    ∃ w : ℂ, w^2=c ∧ w≠0 ∧ ‖w‖≤1 ∧
      ∀ t : ℝ, 0≤t → -e*|(L/w+w*(t:ℂ)).im|≤(L/w+w*(t:ℂ)).re := by
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0<2)
  obtain ⟨w,hw,hwr⟩ : ∃ w:ℂ,w^2=c ∧ 0≤w.re := by
    by_cases h:0≤p.re
    · exact ⟨p,hp,h⟩
    · exact ⟨-p,by simpa using hp,by simpa using (neg_nonneg.mpr (le_of_not_ge h))⟩
  have hnr := congrArg norm hw
  rw [norm_pow] at hnr
  have hs := congrArg Complex.re hw
  simp only [sq,Complex.mul_re] at hs
  have hsum : w.re*w.re+w.im*w.im=‖c‖ := by
    simpa only [Complex.sq_norm,Complex.normSq_apply] using hnr
  have hr : 0<w.re := by
    by_contra! h
    rw [le_antisymm h hwr] at hs
    nlinarith only [hcv,hs,sq_nonneg w.im]
  have hw0 : w≠0 := by intro h; simp [h] at hr
  have hn1 : ‖w‖≤1 := by nlinarith only [hnr,hn,sq_nonneg (‖w‖-1)]
  have hi : |w.im|≤v*w.re := by
    have him := congrArg Complex.im hw
    simp only [sq,Complex.mul_im] at him
    have hz : |c.im|=2*w.re*|w.im| := by
      rw [←him,show w.re*w.im+w.im*w.re=(2*w.re)*w.im by ring,abs_mul,abs_of_pos (by positivity : 0<2*w.re)]
    by_contra! bad
    have rr := mul_pos (add_pos_of_pos_of_nonneg hr (mul_nonneg hv (abs_nonneg w.im))) (sub_pos.mpr bad)
    rw [hz] at hsharp
    nlinarith only [rr,hsharp,congrArg (fun t:ℝ=>v*t) hs,congrArg (fun t:ℝ=>v*t) (sq_abs w.im)]
  let z := L/w
  have heq : w*z=L := by dsimp only [z]; field_simp
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_re,Complex.mul_im] at hre him
  have hL : 0≤L.re := (mul_nonneg hd (abs_nonneg _)).trans htilt
  have hstart : -e*|z.im|≤z.re := by
    by_contra! hh
    have hz : z.re<0 := lt_of_lt_of_le hh (by nlinarith only [mul_nonneg he (abs_nonneg z.im)])
    have hopp : w.im*z.im<0 := by nlinarith only [hre,hL,mul_neg_of_pos_of_neg hr hz]
    have hrea : L.re=w.re*z.re+|w.im| *|z.im| := by rw [←abs_mul,abs_of_neg hopp]; linarith only [hre]
    have hima : |L.im|=w.re*|z.im|+|w.im| *(-z.re) := by
      rcases mul_neg_iff.mp hopp with ⟨hw',hz'⟩ | ⟨hw',hz'⟩
      · rw [←him,abs_of_neg (add_neg (mul_neg_of_pos_of_neg hr hz') (mul_neg_of_pos_of_neg hw' hz)),
          abs_of_neg hz',abs_of_pos hw']; ring
      · rw [←him,abs_of_pos (add_pos (mul_pos hr hz') (mul_pos_of_neg_of_neg hw' hz)),
          abs_of_pos hz',abs_of_neg hw']; ring
    have hcone := (mul_le_mul_of_nonneg_left hi (show 0≤1-e*d by linarith only [hed])).trans
      (show (1-e*d)*(v*w.re)≤(e+d)*w.re by
        rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hangle hwr)
    have hcone' := mul_le_mul_of_nonneg_right hcone (abs_nonneg z.im)
    have hbad := mul_lt_mul_of_pos_left hh (show 0<w.re+d*|w.im| from add_pos_of_pos_of_nonneg hr (mul_nonneg hd (abs_nonneg _)))
    nlinarith only [htilt,hrea,hima,hcone',hbad,congrArg (fun x:ℝ=>d*x) hima]
  refine ⟨w,hw,hw0,hn1,?_⟩
  intro t ht
  change -e*|(z+w*(t:ℂ)).im|≤(z+w*(t:ℂ)).re
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add]
  have hig := mul_le_mul_of_nonneg_left hi he
  have htan : e*|w.im|≤w.re := by
    nlinarith only [hig,mul_le_mul_of_nonneg_right hev hwr]
  have ht' := (abs_sub (z.im+w.im*t) (w.im*t))
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg ht] at ht'
  nlinarith only [hstart,mul_le_mul_of_nonneg_left ht' he,mul_le_mul_of_nonneg_right htan ht]

end Borcea
