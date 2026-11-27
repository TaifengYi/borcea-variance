import Borcea.EndpointExteriorBeta
import Borcea.Rouche

namespace Borcea

/-- A lower real-part bound on the boundary propagates to a closed disk. -/
theorem archive_real_disk {F : ℂ → ℂ} {R L : ℝ} (hR : 0<R)
    (hf : Differentiable ℂ F) (h : ∀ z, ‖z‖=R → L ≤ (F z).re) {z : ℂ} (hz : ‖z‖≤R) :
    L ≤ (F z).re := by
  let G (w : ℂ) := Complex.exp (-F w)
  have hg : Differentiable ℂ G := Complex.differentiable_exp.comp hf.neg
  have hbd (w : ℂ) (hw : w ∈ frontier (Metric.ball (0:ℂ) R)) : ‖G w‖ ≤ Real.exp (-L) := by
    rw [frontier_ball _ hR.ne'] at hw
    simpa [G,Complex.norm_exp] using Real.exp_le_exp.mpr (neg_le_neg (h w (by simpa using hw)))
  have hi := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hbd
    (by simpa [closure_ball _ hR.ne'] using hz : z ∈ closure (Metric.ball (0:ℂ) R))
  simpa [G,Complex.norm_exp] using hi

/-- Bernstein certificates for the real part of the limiting symbol along the circle. -/
private theorem symbol2_boundary (x : ℝ) (hl : -6/5 ≤ x) (hu : x ≤ 6/5) :
    46/100 ≤ 3/2+(59/50)^2/4+(1/2+3*(59/50)^2/2)*x-x^2/2-2*x^3 := by
  by_cases h1 : x ≤ -9/10
  · have hleft : 0 ≤ x+6/5 := by linarith
    have hright : 0 ≤ (-9/10) - x := by linarith
    have hsum : 0 ≤ (50889/50000:ℝ)*(x+6/5)^0*((-9/10)-x)^3 +
        (9987/6250:ℝ)*(x+6/5)^1*((-9/10)-x)^2 +
        (1491/2000:ℝ)*(x+6/5)^2*((-9/10)-x)^1 +
        (348/3125:ℝ)*(x+6/5)^3*((-9/10)-x)^0 := by positivity
    linarith only [hsum]
  by_cases h2 : x ≤ -3/4
  · have hleft : 0 ≤ x+9/10 := by linarith
    have hright : 0 ≤ (-3/4) - x := by linarith
    have hsum : 0 ≤ (348/3125:ℝ)*(x+9/10)^0*((-3/4)-x)^3 +
        (12837/100000:ℝ)*(x+9/10)^1*((-3/4)-x)^2 +
        (3291/100000:ℝ)*(x+9/10)^2*((-3/4)-x)^1 +
        (183/20000:ℝ)*(x+9/10)^3*((-3/4)-x)^0 := by positivity
    linarith only [hsum]
  by_cases h3 : x ≤ -3/5
  · have hleft : 0 ≤ x+3/4 := by linarith
    have hright : 0 ≤ (-3/5) - x := by linarith
    have hsum : 0 ≤ (183/20000:ℝ)*(x+3/4)^0*((-3/5)-x)^3 +
        (2199/100000:ℝ)*(x+3/4)^1*((-3/5)-x)^2 +
        (10653/100000:ℝ)*(x+3/4)^2*((-3/5)-x)^1 +
        (4347/50000:ℝ)*(x+3/4)^3*((-3/5)-x)^0 := by positivity
    linarith only [hsum]
  by_cases h4 : x ≤ 0
  · have hleft : 0 ≤ x+3/5 := by linarith
    have hright : 0 ≤ -x := by linarith
    have hsum : 0 ≤ (4347/50000:ℝ)*(x+3/5)^0*(-x)^3 +
        (43899/50000:ℝ)*(x+3/5)^1*(-x)^2 +
        (130557/50000:ℝ)*(x+3/5)^2*(-x)^1 +
        (13881/10000:ℝ)*(x+3/5)^3*(-x)^0 := by positivity
    linarith only [hsum]
  have hleft : 0 ≤ x := by linarith
  have hright : 0 ≤ (6/5) - x := by linarith
  have hsum : 0 ≤ (13881/10000:ℝ)*(x)^0*((6/5)-x)^3 +
      (363531/50000:ℝ)*(x)^1*((6/5)-x)^2 +
      (482847/50000:ℝ)*(x)^2*((6/5)-x)^1 +
      (15921/50000:ℝ)*(x)^3*((6/5)-x)^0 := by positivity
  linarith only [hsum]

private theorem symbol3_boundary (x : ℝ) (hl : -6/5 ≤ x) (hu : x ≤ 6/5) :
    48/100 ≤ 3/2-2*(59/50)^4/9+(1/2+(59/50)^2)*x+16*(59/50)^2*x^2/9-4*x^3/3-16*x^4/9 := by
  by_cases h1 : x ≤ 0
  · have hleft : 0 ≤ x+6/5 := by linarith
    have hright : 0 ≤ -x := by linarith
    have hsum : 0 ≤ (14074439/28125000:ℝ)*(x+6/5)^0*(-x)^4 +
        (17497582/3515625:ℝ)*(x+6/5)^1*(-x)^3 +
        (1344689/4687500:ℝ)*(x+6/5)^2*(-x)^2 +
        (301507/3515625:ℝ)*(x+6/5)^3*(-x)^1 +
        (16570139/28125000:ℝ)*(x+6/5)^4*(-x)^0 := by positivity
    linarith only [hsum]
  have hleft : 0 ≤ x := by linarith
  have hright : 0 ≤ (6/5) - x := by linarith
  have hsum : 0 ≤ (16570139/28125000:ℝ)*(x)^0*((6/5)-x)^4 +
      (16268632/3515625:ℝ)*(x)^1*((6/5)-x)^3 +
      (65213189/4687500:ℝ)*(x)^2*((6/5)-x)^2 +
      (49198957/3515625:ℝ)*(x)^3*((6/5)-x)^1 +
      (12211439/28125000:ℝ)*(x)^4*((6/5)-x)^0 := by positivity
  linarith only [hsum]

private theorem symbol_limit_disk (p : ℕ) (hp : p=2 ∨ p=3) (w : ℂ) (hw : ‖w‖ ≤ 59/50) :
    (if p=2 then 46/100 else 48/100 : ℝ) ≤
      (((3/2:ℂ)-w)*(if p=2 then 1+w+w^2/2 else 1+w+2*w^2/3+2*w^3/9)).re := by
  apply archive_real_disk (by norm_num : (0:ℝ)<59/50) _ _ hw
  · rcases hp with rfl|rfl <;> norm_num <;> fun_prop
  intro z hz
  have hh : z.re^2+z.im^2 = (59/50:ℝ)^2 := by
    calc
      _ = Complex.normSq z := by simp [Complex.normSq_apply,pow_two]
      _ = _ := by rw [Complex.normSq_eq_norm_sq,hz]
  have hr := Complex.abs_re_le_norm z
  rw [hz,abs_le] at hr
  rcases hp with rfl|rfl
  · have h := symbol2_boundary z.re (by linarith only [hr.1]) (by linarith only [hr.2])
    norm_num [pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im] at *
    nlinarith only [h,hh,congrArg (fun t : ℝ => z.re*t) hh]
  · have h := symbol3_boundary z.re (by linarith only [hr.1]) (by linarith only [hr.2])
    norm_num [pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im] at *
    nlinarith only [h,hh,congrArg (fun t : ℝ => z.re*t) hh,
      congrArg (fun t : ℝ => z.re^2*t) hh,congrArg (fun t : ℝ => z.im^2*t) hh]

/-- The first archived collision-symbol band, using a common rational radius
and multiplier. The count is the number of large reciprocal displacements. -/
theorem endpointBeta_symbol_two_three {H p : ℕ} (hH : 294≤H) (hp : p=2 ∨ p=3)
    (w : ℂ) (hw : ‖w‖≤59/50) :
    45/100 ≤ (((3/2:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re := by
  let B : ℝ := (H:ℝ)+2
  have hB : 296≤B := by dsimp [B]; exact_mod_cast (show 296≤H+2 by omega)
  have hpB : 0<B := by linarith
  have h1 : 0<B+1 := by linarith
  have h2 : 0<B+2 := by linarith
  let Q := if p=2 then 1+w+w^2/2 else 1+w+2*w^2/3+2*w^3/9
  let A := endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))
  have hlim := symbol_limit_disk p hp w hw
  change _ ≤ (((3/2:ℂ)-w)*Q).re at hlim
  have hM : ‖(3/2:ℂ)-w‖ ≤ 27/10 := by
    have h := norm_sub_le (3/2:ℂ) w
    norm_num at h
    linarith only [hw,h]
  have hRe := Complex.re_le_norm (((3/2:ℂ)-w)*(Q-A))
  rw [mul_sub,Complex.sub_re] at hRe
  rw [←mul_sub,norm_mul] at hRe
  have hw2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hw3 := pow_le_pow_left₀ (norm_nonneg _) hw 3
  rcases hp with rfl|rfl
  · have he : Q-A = ((1/(2*(B+1)):ℝ):ℂ)*w^2 := by
      dsimp [Q,A]
      norm_num [endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ (Nat.zero_le _),
        Nat.ascFactorial,Nat.choose] 
      simp [B]
      field_simp (disch := norm_cast <;> positivity)
      ring
    have hc : 1/(2*(B+1)) ≤ 1/500 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hB])
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_pow] at hRe
    have herr := mul_le_mul hM (mul_le_mul hc hw2 (by positivity) (by norm_num))
      (by positivity) (by norm_num)
    change 46/100 ≤ (((3/2:ℂ)-w)*Q).re at hlim
    change 45/100 ≤ (((3/2:ℂ)-w)*A).re
    linarith only [hRe,herr,hlim]
  · let d : ℝ := 2/(3*(B+1))
    let e : ℝ := 2*(3*B+2)/(9*(B+1)*(B+2))
    have he : Q-A = (d:ℂ)*w^2 + (e:ℂ)*w^3 := by
      dsimp [Q,A,d,e]
      norm_num [endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising _ _ _ _ (Nat.zero_le _),
        Nat.ascFactorial,Nat.choose]
      simp [B]
      field_simp (disch := norm_cast <;> positivity)
      ring
    have hd : d≤1/400 := (div_le_iff₀ (by positivity : 0<3*(B+1))).mpr (by linarith only [hB])
    have he' : e≤d := by
      dsimp [e,d]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h1]
    have hd0 : 0≤d := by dsimp [d]; positivity
    have he0 : 0≤e := by dsimp [e]; positivity
    have hab := norm_add_le ((d:ℂ)*w^2) ((e:ℂ)*w^3)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hd0,
      Real.norm_of_nonneg he0,norm_pow,norm_pow] at hab
    have herr := mul_le_mul hM (hab.trans (add_le_add (mul_le_mul hd hw2 (by positivity) (by norm_num))
      (mul_le_mul (he'.trans hd) hw3 (by positivity) (by norm_num)))) (norm_nonneg _) (by norm_num)
    rw [he] at hRe
    change 48/100 ≤ (((3/2:ℂ)-w)*Q).re at hlim
    change 45/100 ≤ (((3/2:ℂ)-w)*A).re
    linarith only [hRe,herr,hlim]

end Borcea

