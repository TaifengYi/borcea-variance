import Borcea.EndpointOuterAngularFloor

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

private theorem inner_annulus_scalar {a t r H k s : ℝ} (ha : 0<a) (hk : 1≤k) (hs0 : 0≤s) (hs : 1≤s*a) (hg : 0≤k-(k+1)*s-s^2) (ht : 0<t) (ht1 : t≤1)
    (hr : -1≤r) (hr' : r≤1) (hH : 1-a*t*r≤t*H) (hH' : a*t-r≤t*H) :
    0≤a*t^2+((k+1)*a-1)*(t*r)+k*H-(k+1) := by
  let L := (1-t)*(k-t)*(a*t+1)
  let U := t*(a*t^2+((k+1)*a-1)*t-(k+1))+k*|a*t-1|
  have l0 : 0≤L := by dsimp [L]; positivity [show 0≤1-t by linarith,show 0≤k-t by linarith]
  have u0 : 0≤U := by
    rcases le_total 1 (a*t) with h|h
    · dsimp only [U];rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤t^2+(k+1)*t+k by positivity [show 0≤k by linarith only [hk]])]
    · have t2 : t≤s := (mul_le_mul_iff_right₀ ha).mp (by nlinarith only [h,hs] : a*t≤a*s)
      have sg : 0≤k-(k+1)*t-t^2 := by nlinarith only [pow_le_pow_left₀ ht.le t2 2,mul_le_mul_of_nonneg_left t2 (show 0≤k+1 by linarith),hg]
      dsimp only [U];rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) sg]
  have mix : (1-r)/2*L+(1+r)/2*U≤t*(a*t^2+((k+1)*a-1)*(t*r)+k*H-(k+1)) := by
    rcases le_total 1 (a*t) with h|h
    · dsimp only [L,U];rw [abs_of_nonneg (sub_nonneg.mpr h)];nlinarith only [mul_le_mul_of_nonneg_left hH' (show 0≤k by linarith only [hk])]
    · dsimp only [L,U];rw [abs_of_nonpos (sub_nonpos.mpr h)];nlinarith only [mul_le_mul_of_nonneg_left hH (show 0≤k by linarith only [hk])]
  apply nonneg_of_mul_nonneg_right _ ht
  exact (add_nonneg (mul_nonneg (by linarith only [hr']) l0) (mul_nonneg (by linarith only [hr]) u0)).trans mix

/-- A real-axis supporting inequality for the reciprocal mass at marks beyond one. -/
theorem EndpointViolation.inner_annulus_linear_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {k s : ℝ} (hk : 1≤k) (hs0 : 0≤s) (hs : 1≤s*a) (hg : 0≤k-(k+1)*s-s^2) :
    let q := reciprocalFamily a ζ
    (m:ℝ)≤a*(∑j,‖q j‖^2)+((k+1)*a-1)*(∑j,(q j).re) := by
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
      0≤a*‖q j‖^2+((k+1)*a-1)*(q j).re+k*‖ζ j‖-(k+1) := by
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
    have ss := inner_annulus_scalar v.radius_pos hk hs0 hs hg t0 t1 lr ur p0 p1
    rwa [tr] at ss
  have H := Finset.sum_le_sum (s:=Finset.univ) fun j _ => point j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_const_zero] at H
  dsimp only
  nlinarith only [H,mul_le_mul_of_nonneg_left sumH (show 0≤k by linarith only [hk])]

end Borcea
