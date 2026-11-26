import Borcea.QuarticEndpoint

namespace Borcea.QuarticEndpoint

private noncomputable def pairForm (x y : ℝ) := (5*x^2+2*x*y+5*y^2)/12

private theorem pair_polynomial (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2^6*(5*a^6+2*a^3*b^3+5*b^6)^5 ≤ 12^5*(a^5+b^5)^6 := by
  suffices ordered : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      0 ≤ 12^5*((u+v)^5+v^5)^6-2^6*(5*(u+v)^6+2*(u+v)^3*v^3+5*v^6)^5 by
    rcases le_total b a with h | h
    · simpa only [sub_add_cancel,sub_nonneg] using ordered (a-b) b (sub_nonneg.mpr h) hb
    · have H := ordered (b-a) a (sub_nonneg.mpr h) ha
      rw [sub_add_cancel] at H
      linarith only [H]
  intro u v hu hv
  ring_nf
  positivity

/-- A quadratic lower bound for the two-point 5/3 power mean. -/
private theorem pair53 {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : r^2 ≤ pairForm x y) :
    r^(5/3:ℝ) ≤ (x^(5/3:ℝ)+y^(5/3:ℝ))/2 := by
  let a := x^(1/3:ℝ)
  let b := y^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 ≤ b := Real.rpow_nonneg hy _
  have cube (v : ℝ) (hv : 0 ≤ v) : (v^(1/3:ℝ))^3=v := by
    rw [← Real.rpow_mul_natCast hv]; norm_num
  have fifth (v : ℝ) (hv : 0 ≤ v) : (v^(1/3:ℝ))^5=v^(5/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hv]; norm_num
  have hh : r^2 ≤ (5*a^6+2*a^3*b^3+5*b^6)/12 := by
    dsimp only [pairForm] at h
    rw [show a^6=(a^3)^2 by ring,show b^6=(b^3)^2 by ring,cube x hx,cube y hy]
    exact h
  have hs := pow_le_pow_left₀ (sq_nonneg r) hh 5
  have hp := pair_polynomial a b ha hb
  rw [← fifth x hx,← fifth y hy]
  change _ ≤ (a^5+b^5)/2
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hr _) (by positivity) (by decide : 6 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast hr]
  norm_num
  linarith only [hs,hp]

private theorem pair_chord (u v : ℂ) :
    ‖u‖^2+(2/3)*‖v‖^2 ≤ pairForm ‖u+v‖ ‖u-v‖ := by
  have h := norm_sub_norm_le (u^2) (v^2)
  rw [show u^2-v^2=(u+v)*(u-v) by ring,norm_mul,norm_pow,norm_pow] at h
  have hp : ‖u+v‖^2+‖u-v‖^2=2*(‖u‖^2+‖v‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  dsimp [pairForm]
  linarith

private theorem pair_mark (b : ℂ) :
    1+b.im^2+(2/3)*b.re^2 ≤ pairForm ‖(1:ℂ)+b‖ ‖(1:ℂ)-b‖ := by
  have h : 1-b.re^2+b.im^2 ≤ ‖(1:ℂ)+b‖*‖(1:ℂ)-b‖ := by
    rw [← norm_mul, show ((1:ℂ)+b)*(1-b)=1-b*b by ring]
    have he := Complex.re_le_norm (1-b*b)
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re] at he
    linarith
  dsimp [pairForm]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_add,zero_sub]
  linarith

private theorem pair_combine {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pairForm a b+(2/3)*pairForm x y ≤
      pairForm (Real.sqrt (a^2+(2/3)*x^2)) (Real.sqrt (b^2+(2/3)*y^2)) := by
  let l := Real.sqrt (a^2+(2/3)*x^2)
  let r := Real.sqrt (b^2+(2/3)*y^2)
  have hl : l^2=a^2+(2/3)*x^2 := Real.sq_sqrt (by positivity)
  have hr : r^2=b^2+(2/3)*y^2 := Real.sq_sqrt (by positivity)
  have hc : a*b+(2/3)*x*y ≤ l*r := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,hl,hr]
    nlinarith only [sq_nonneg (a*y-b*x)]
  change _ ≤ pairForm l r
  unfold pairForm
  rw [hl,hr]
  linarith

/-- Retaining both opposite-pair midpoints gives a larger quartic test disk.
The additional term depends on the third Hadamard coordinate and holds for
every trial center. -/
theorem marked_of_enlarged_disk {b c w : ℂ}
    (hw : w^3-(1+b^2+c^2)*w-2*b*c=0)
    (hr : ‖1+b+c-w‖^2 ≤ 1+b.im^2+(2/3)*b.re^2+(2/3)*‖c‖^2) :
    MarkedBound (5/3) (roots 1 b c) 0 := by
  intro h
  refine ⟨w,by rw [derivative_at]; simp [hw],?_⟩
  let L := Real.sqrt (‖(1:ℂ)+b‖^2+(2/3)*‖c-h‖^2)
  let R := Real.sqrt (‖(1:ℂ)-b‖^2+(2/3)*‖c+h‖^2)
  have hl : L^2 = ‖(1:ℂ)+b‖^2+(2/3)*‖c-h‖^2 := Real.sq_sqrt (by positivity)
  have hr' : R^2 = ‖(1:ℂ)-b‖^2+(2/3)*‖c+h‖^2 := Real.sq_sqrt (by positivity)
  have h01 := pair_chord ((1:ℂ)+b) (c-h)
  have h23 := pair_chord ((1:ℂ)-b) (c+h)
  have hc := pair_chord c h
  have H' := pair_combine (norm_nonneg ((1:ℂ)+b)) (norm_nonneg ((1:ℂ)-b))
    (norm_nonneg (c-h)) (norm_nonneg (c+h))
  change _ ≤ pairForm L R at H'
  have hcr : pairForm ‖c+h‖ ‖c-h‖=pairForm ‖c-h‖ ‖c+h‖ := by unfold pairForm; ring
  have hmain := pair53 (norm_nonneg (1+b+c-w)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (show ‖1+b+c-w‖^2 ≤ pairForm L R by
      linarith only [hr,pair_mark b,hc,H',hcr,sq_nonneg ‖h‖])
  have h₁ := pair53 (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by rw [hl]; exact h01 : L^2 ≤ _)
  have h₂ := pair53 (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by rw [hr']; exact h23 : R^2 ≤ _)
  have n₀ : ‖1+b+(c-h)‖ = ‖1+b+c-h‖ := by congr 1; ring
  have n₁ : ‖1+b-(c-h)‖ = ‖-1-b+c-h‖ := by rw [← norm_neg]; congr 1; ring
  have n₂ : ‖1-b+(c+h)‖ = ‖-1+b-c-h‖ := by rw [← norm_neg]; congr 1; ring
  have n₃ : ‖1-b-(c+h)‖ = ‖1-b-c-h‖ := by congr 1; ring
  rw [n₀,n₁] at h₁
  rw [n₂,n₃] at h₂
  simp only [Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero,dist_eq_norm,roots,Nat.cast_ofNat]
  linarith only [hmain,h₁,h₂]

end Borcea.QuarticEndpoint
