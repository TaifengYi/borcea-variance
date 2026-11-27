import Borcea.EndpointCompactMomentFloor

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

noncomputable def outerAngularCoefficient (a : ℝ) := if 4≤a then a-1 else (a+2)/3

private theorem outer_angular_scalar {a t r H : ℝ} (ha : 3≤a) (haHi : a≤6) (ht : 0<t) (ht1 : t≤1)
    (hr : -1≤r) (hr' : r≤1) (hH : 1-a*t*r≤t*H) (hH' : a*t-r≤t*H) :
    outerAngularCoefficient a*(t^2-(t*r)^2) ≤ a*t^2+(2*a-1)*(t*r)+H-2 := by
  let L := (1-t)^2*(a*t+1)
  let U := t*(a*t^2+(2*a-1)*t-2)+|a*t-1|
  let V := outerAngularCoefficient a*t^3
  have k0 : 0≤outerAngularCoefficient a := by unfold outerAngularCoefficient; split <;> linarith
  have sl : 0≤L := by dsimp [L]; positivity
  have hh : 0≤(1-r)/2 := by linarith
  have hh' : 0≤(1+r)/2 := by linarith
  have av : 0≤V := by dsimp only [V]; positivity
  have mixed : (1-r)/2*L+(1+r)/2*U≤t*(a*t^2+(2*a-1)*(t*r)+H-2) := by
    rcases le_total 1 (a*t) with h|h
    · dsimp only [L,U]; rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [hH']
    · dsimp only [L,U]; rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [hH]
  have up : 0≤U := by
    rcases le_total 1 (a*t) with h|h
    · dsimp only [U];rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1+t))]
    · have t3 : t≤1/3 := by nlinarith only [h,mul_le_mul_of_nonneg_right ha ht.le]
      have s : 0≤1-2*t-t^2 := by nlinarith only [pow_le_pow_left₀ ht.le t3 2,t3]
      dsimp only [U];rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) s]
  apply (mul_le_mul_iff_right₀ ht).mp
  let cut : ℝ := if 4≤a then 3/8 else 9/20
  rcases le_total t cut with h|h
  · have b : 4*V≤L := by
      by_cases ha4 : 4≤a
      · have hc : t≤3/8 := by simpa [cut,ha4] using h
        have w : (25/9)*t^2≤(1-t)^2 := by
          nlinarith only [mul_nonneg (show 0≤1-(8/3)*t by linarith) (show 0≤1+(2/3)*t by positivity)]
        have e : (a+2)*t≤a*t+1 := by linarith only [hc]
        dsimp only [L,V,outerAngularCoefficient]; simp only [ite_true,ha4]
        by_cases ha10 : a≤7
        · nlinarith only [mul_le_mul w e (by positivity : 0≤(a+2)*t) (sq_nonneg (1-t)),
            mul_le_mul_of_nonneg_right (by linarith only [ha10] : 4*(a-1)≤25/9*(a+2)) (pow_nonneg ht.le 3)]
        · linarith only [haHi,le_of_not_ge ha10]
      · have hc : t≤9/20 := by simpa [cut,ha4] using h
        have w : (4/3)*t^2≤(1-t)^2 := by nlinarith only [hc,pow_le_pow_left₀ ht.le hc 2]
        have e : (a+2)*t≤a*t+1 := by linarith only [hc]
        dsimp only [L,V,outerAngularCoefficient]; simp only [ite_false,ha4]
        nlinarith only [mul_le_mul w e (by positivity : 0≤(a+2)*t) (sq_nonneg (1-t))]
    have e' : (1-r^2)≤2*(1-r) := by nlinarith only [sq_nonneg (1-r)]
    dsimp only [V] at *
    nlinarith only [mixed,mul_le_mul_of_nonneg_left b hh,mul_nonneg hh' up,
      mul_le_mul_of_nonneg_left e' av]
  · have c3 : 3/8≤t := by dsimp only [cut] at h; split at h <;> linarith only [h]
    have at1 : 1≤a*t := by nlinarith only [mul_le_mul_of_nonneg_right ha ht.le,c3]
    have z : 0≤(3*a-4)*t^2+(a-3)*t-1 := by
      by_cases hj : 4≤a
      · nlinarith only [mul_le_mul_of_nonneg_right (show 8≤3*a-4 by linarith) (sq_nonneg t),
          pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/8) c3 2,mul_nonneg (sub_nonneg.mpr ha) ht.le]
      · have hc : 9/20≤t := by simpa [cut,hj] using h
        nlinarith only [mul_le_mul_of_nonneg_right (show 5≤3*a-4 by linarith) (sq_nonneg t),
          pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/20) hc 2,mul_nonneg (sub_nonneg.mpr ha) ht.le]
    have b : 4*V≤U := by
      dsimp only [U,V];rw [abs_of_nonneg (sub_nonneg.mpr at1)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) z,mul_le_mul_of_nonneg_right
        (show outerAngularCoefficient a≤a-1 by unfold outerAngularCoefficient;split <;> linarith) (pow_nonneg ht.le 3)]
    have e' : 1-r^2≤2*(1+r) := by nlinarith only [sq_nonneg (1+r)]
    dsimp only [V] at *
    nlinarith only [mixed,mul_le_mul_of_nonneg_left b hh',mul_nonneg hh sl,
      mul_le_mul_of_nonneg_left e' av]

/-- Outer marks force extra reciprocal mass whenever the imaginary moment grows. -/
theorem EndpointViolation.outer_angular_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3≤a) (haHi : a≤6) :
    let q := reciprocalFamily a ζ
    (m:ℝ)+outerAngularCoefficient a*(∑j,(q j).im^2)≤a*(∑j,‖q j‖^2)+(2*a-1)*(∑j,(q j).re) := by
  let q := reciprocalFamily a ζ
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have h := critical_convex_average (by omega : 2≤m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at h
  have sumH : (∑j,‖ζ j‖)≤m := by
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
      List.map_ofFn,List.sum_ofFn,Function.comp_def,div_le_one hmR] using h
  have point (j : Fin m) :
      outerAngularCoefficient a*(q j).im^2≤a*‖q j‖^2+(2*a-1)*(q j).re+‖ζ j‖-2 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hd : 1<‖(a:ℂ)-ζ j‖ := by simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    have hne : (a:ℂ)-ζ j≠0 := norm_ne_zero_iff.mp (by linarith : ‖(a:ℂ)-ζ j‖≠0)
    let t := ‖q j‖
    let r := (q j).re/t
    have t0 : 0<t := by dsimp [t,q,reciprocalFamily]; rw [norm_inv]; positivity
    have t1 : t≤1 := by change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ hd.le
    have tr : t*r=(q j).re := by dsimp [r];field_simp
    have lr : -1≤r := (le_div_iff₀ t0).mpr (by linarith only [(Complex.abs_re_le_norm (q j)),neg_le_abs (q j).re])
    have ur : r≤1 := (div_le_iff₀ t0).mpr (by linarith only [Complex.re_le_norm (q j)])
    have id : ζ j*q j=(a:ℂ)*q j-1 := by
      have H : ((a:ℂ)-ζ j)*q j=1 := mul_inv_cancel₀ hne
      linear_combination -H
    have hproj := Complex.re_le_norm (-(ζ j*q j))
    rw [norm_neg,norm_mul,id,Complex.neg_re,Complex.sub_re,Complex.mul_re] at hproj
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.one_re] at hproj
    have p0 : 1-a*t*r≤t*‖ζ j‖ := by nlinarith only [hproj,congrArg (fun w => a*w) tr]
    have p1 : a*t-r≤t*‖ζ j‖ := by
      apply (mul_le_mul_iff_right₀ t0).mp
      have p := Complex.re_le_norm (ζ j*q j*conj (q j))
      rw [norm_mul,norm_mul,Complex.norm_conj,id,sub_mul,mul_assoc,Complex.mul_conj,one_mul] at p
      simp only [Complex.sub_re,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at p
      have s : t^2=(q j).normSq := Complex.sq_norm _
      dsimp only [t] at *
      nlinarith only [p,congrArg (fun w => a*w) s,tr]
    have ss := outer_angular_scalar ha haHi t0 t1 lr ur p0 p1
    rw [tr] at ss
    have s : t^2=(q j).re^2+(q j).im^2 := by rw [show t^2=(q j).normSq from Complex.sq_norm _,Complex.normSq_apply];ring
    rw [s,add_sub_cancel_left] at ss
    rw [←s] at ss
    exact ss
  have H := Finset.sum_le_sum (s:=Finset.univ) fun j _ => point j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at H
  dsimp only
  linarith only [H,sumH]

end Borcea
