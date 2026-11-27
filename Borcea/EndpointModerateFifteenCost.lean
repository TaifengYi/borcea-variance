import Borcea.EndpointFiniteGaussianWindow

namespace Borcea
open MeasureTheory Set

/-- Exact third moment on a bounded Gaussian interval. -/
theorem gaussian_cubic_interval {k a : ℝ} (h : 0<k) :
    (∫u in (0:ℝ)..a,u^3*Real.exp (-k*u^2))=
      (1-(1+k*a^2)*Real.exp (-k*a^2))/(2*k^2) := by
  let F (u : ℝ) := -(1+k*u^2)*Real.exp (-k*u^2)/(2*k^2)
  have dF (u : ℝ) : HasDerivAt F (u^3*Real.exp (-k*u^2)) u := by
    have dp := ((hasDerivAt_id u).pow 2).const_mul k
    have d := (((dp.const_add 1).neg.mul dp.neg.exp).div_const (2*k^2))
    simp only [Pi.pow_apply,id_eq,Pi.neg_apply,Pi.mul_apply,Nat.reduceSub,pow_one,mul_one,
      Nat.cast_ofNat] at d
    convert d using 1 <;> try rfl
    · funext t; simp only [F,neg_mul]
    · rw [neg_mul]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>dF u)
    ((by fun_prop : Continuous (fun u : ℝ=>u^3*Real.exp (-k*u^2))).intervalIntegrable _ _)]
  simp [F]; ring

namespace ModerateFifteen

noncomputable def decay : ℝ := 28/125
noncomputable def fraction (X : ℝ) := 1-(1+decay*X)*Real.exp (-decay*X)

theorem fraction_nonneg {X : ℝ} : 0≤fraction X := by
  dsimp only [fraction]
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,sub_nonneg,div_le_one (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (decay*X)]

private theorem fraction_mono {X Y : ℝ} (hx : 0≤X) (hy : X≤Y) : fraction X≤fraction Y := by
  have hd : 0≤decay := by norm_num [decay]
  have he := Real.add_one_le_exp (decay*(Y-X))
  have H : 1+decay*Y≤(1+decay*X)*Real.exp (decay*(Y-X)) := by
    nlinarith only [he,mul_le_mul_of_nonneg_left
      (Real.one_le_exp (mul_nonneg hd (sub_nonneg.mpr hy))) (mul_nonneg hd hx)]
  have hh := mul_le_mul_of_nonneg_right H (Real.exp_nonneg (-decay*Y))
  rw [mul_assoc,←Real.exp_add,show decay*(Y-X)+ -decay*Y= -decay*X by ring] at hh
  dsimp [fraction]; linarith only [hh]

private theorem exp128_lower {x : ℝ} (h : 0≤1+x/128) : (1+x/128)^128≤Real.exp x := by
  have p := pow_le_pow_left₀ h (by linarith only [Real.add_one_le_exp (x/128)] :
    1+x/128≤Real.exp (x/128)) 128
  rw [←Real.exp_nat_mul] at p
  norm_num only [Nat.cast_ofNat] at p
  rwa [show (128:ℝ)*(x/128)=x by ring] at p

private theorem tail_price {L X : ℝ} (hL : 0≤L) (h : L≤X) :
    Real.exp (-(17/60)*X)≤1/(1+(17/60)*L/128)^128 := by
  rw [neg_mul,Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (exp128_lower (x:=(17/60)*L) (by positivity)).trans (Real.exp_le_exp.mpr (by linarith))

private theorem fraction_price {X U : ℝ} (hx : 0≤X) (h : X≤U) (hu : decay*U≤128) :
    fraction X≤1-(1+decay*U)*(1-decay*U/128)^128 := by
  apply (fraction_mono hx h).trans
  have p := exp128_lower (x:=-decay*U) (by linarith only [hu])
  rw [show 1+ -decay*U/128 = 1-decay*U/128 by ring] at p
  dsimp only [fraction]
  have d : 0≤decay := by norm_num [decay]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left p
    (show 0≤1+decay*U by linarith only [mul_nonneg d (hx.trans h)])) _

private theorem rational_row (L U d : ℚ)
    (h : (1+d)*(27/400+(1/(34*(28/125)^2))*(1-(1+28/125*U)*(1-28/125*U/128)^128)
      +(5/2)/(1+(17/60)*L/128)^128)<85/100) :
    (1+(d:ℝ))*(27/400+(1/(34*decay^2))*(1-(1+decay*(U:ℝ))*(1-decay*(U:ℝ)/128)^128)
      +(5/2)/(1+(17/60)*(L:ℝ)/128)^128)<85/100 := by
  dsimp only [decay]
  simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,
    Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr h

/-- The moderate inner annulus has enough Gaussian mass at every possible
scaled length, including the unbounded degree limit. -/
theorem scalar_cost {X b : ℝ} (hX : 34/3≤X) (hb : 0≤b)
    (hsize : ∀d : ℝ, 0≤d → 1≤d^2*X → b≤1+d) :
    b*(27/400 + (1/(34*decay^2))*fraction X + (5/2)*Real.exp (-(17/60)*X))<85/100 := by
  let price := 27/400 + (1/(34*decay^2))*fraction X + (5/2)*Real.exp (-(17/60)*X)
  have hx : 0≤X := by linarith only [hX]
  have hp : 0≤price := by dsimp only [price]; have hf := fraction_nonneg (X:=X); positivity
  have row (L U d : ℝ) (l : L≤X) (u : X≤U) (l0 : 0≤L) (hd : 0≤d)
      (h1 : 1≤d^2*L) (h2 : decay*U≤128)
      (h3 : (1+d)*(27/400+(1/(34*decay^2))*(1-(1+decay*U)*(1-decay*U/128)^128)
        +(5/2)/(1+(17/60)*L/128)^128)<85/100) : b*price<85/100 := by
    have bnd := hsize d hd (h1.trans (mul_le_mul_of_nonneg_left l (sq_nonneg d)))
    have ep := tail_price l0 l
    have fp := fraction_price hx u h2
    have hit : price≤27/400+(1/(34*decay^2))*(1-(1+decay*U)*(1-decay*U/128)^128)+
        (5/2)/(1+(17/60)*L/128)^128 := by
      dsimp only [price]
      rw [←mul_one_div (5/2:ℝ) _]
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left fp (by positivity : 0≤1/(34*decay^2))) _)
        (mul_le_mul_of_nonneg_left ep (by norm_num))
    exact (mul_le_mul bnd hit hp (by positivity)).trans_lt h3
  change b*price<85/100
  by_cases h13 : X≤13
  · apply row (34/3) 13 (3/10) hX h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num [decay])
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rational_row (34/3) 13 (3/10) (by decide +kernel)
  by_cases h16 : X≤16
  · apply row 13 16 (7/25) (le_of_not_ge h13) h16 (by norm_num) (by norm_num) (by norm_num) (by norm_num [decay])
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rational_row 13 16 (7/25) (by decide +kernel)
  by_cases h21 : X≤21
  · apply row 16 21 (1/4) (le_of_not_ge h16) h21 (by norm_num) (by norm_num) (by norm_num) (by norm_num [decay])
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using rational_row 16 21 (1/4) (by decide +kernel)
  by_cases h28 : X≤28
  · apply row 21 28 (11/50) (le_of_not_ge h21) h28 (by norm_num) (by norm_num) (by norm_num) (by norm_num [decay])
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rational_row 21 28 (11/50) (by decide +kernel)
  have hx28 := le_of_not_ge h28
  have bnd := hsize (19/100) (by norm_num) (by linarith only [hx28])
  have ep := tail_price (by norm_num : (0:ℝ)≤28) hx28
  have d : 0≤decay := by norm_num [decay]
  have f : fraction X≤1 := by dsimp [fraction]; linarith only [mul_nonneg (show 0≤1+decay*X by positivity) (Real.exp_nonneg (-decay*X))]
  have hit : price≤27/400+1/(34*decay^2)+(5/2)/(1+(17/60)*28/128)^128 := by
    dsimp only [price]
    rw [←mul_one_div (5/2:ℝ) _]
    apply add_le_add _ (mul_le_mul_of_nonneg_left ep (by norm_num))
    exact add_le_add_right (mul_le_of_le_one_right (by positivity : 0≤1/(34*decay^2)) f) _
  have bound : (1+(19/100:ℚ))*(27/400+1/(34*(28/125)^2)+(5/2)/(1+(17/60)*28/128)^128)<85/100 :=
    by decide +kernel
  apply (mul_le_mul bnd hit hp (by norm_num)).trans_lt
  dsimp only [decay]
  simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,
    Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr bound

end ModerateFifteen
end Borcea
