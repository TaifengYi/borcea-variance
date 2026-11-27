import Borcea.EndpointOuterAngularFloor

namespace Borcea
open BorceaVariance
open scoped ComplexConjugate

private theorem variable_floor_scalar {a t r H γ : ℝ} (ha : 1<a) (hγ : 1≤γ) (hg : a+1≤γ*a*(a-1)) (ht : 0<t) (ht1 : t≤1)
    (hr : -1≤r) (hr' : r≤1) (hH : 1-a*t*r≤t*H) (hH' : a*t-r≤t*H) :
    0≤a*t^2+((γ+1)*a-1)*(t*r)+γ*H-(γ+1) := by
  have γ0 : 0≤γ := by linarith only [hγ]
  let L := (1-t)*(γ-t)*(a*t+1)
  let U := t*(a*t^2+((γ+1)*a-1)*t-(γ+1))+γ*|a*t-1|
  have l0 : 0≤L := by dsimp [L]; positivity [show 0≤1-t by linarith,show 0≤γ-t by linarith]
  have u0 : 0≤U := by
    rcases le_total 1 (a*t) with h|h
    · dsimp only [U];rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤t^2+(γ+1)*t+γ by positivity)]
    · have ap : 0<a := by linarith only [ha]
      have t2 : t≤1/a := (le_div_iff₀ ap).mpr (by linarith only [h])
      have s : 0≤γ-(γ+1)*t-t^2 := by
        apply (mul_nonneg_iff_of_pos_right (sq_pos_of_pos ap)).mp
        have eq : (1/a:ℝ)*a^2=a := by field_simp
        have eq2 : (1/a:ℝ)^2*a^2=1 := by field_simp
        nlinarith only [hg, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t2
          (sq_nonneg a)) (show 0≤γ+1 by linarith only [hγ]),mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ht.le t2 2) (sq_nonneg a),eq2,congrArg (fun z:ℝ=>z*(γ+1)) eq]
      dsimp only [U];rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) s]
  have mix : (1-r)/2*L+(1+r)/2*U≤t*(a*t^2+((γ+1)*a-1)*(t*r)+γ*H-(γ+1)) := by
    rcases le_total 1 (a*t) with h|h
    · dsimp only [L,U];rw [abs_of_nonneg (sub_nonneg.mpr h)];nlinarith only [mul_le_mul_of_nonneg_right hH' γ0]
    · dsimp only [L,U];rw [abs_of_nonpos (sub_nonpos.mpr h)];nlinarith only [mul_le_mul_of_nonneg_right hH γ0]
  apply nonneg_of_mul_nonneg_right _ ht
  exact (add_nonneg (mul_nonneg (by linarith only [hr']) l0) (mul_nonneg (by linarith only [hr]) u0)).trans mix

/-- The endpoint triangle constraints give a reciprocal-mass floor throughout the superunit annulus. -/
theorem EndpointViolation.variable_radius_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {γ : ℝ} (ha : 1<a) (hγ : 1≤γ) (hg : a+1≤γ*a*(a-1)) :
    let q := reciprocalFamily a ζ
    (m:ℝ)≤a*(∑j,‖q j‖^2)+((γ+1)*a-1)*(∑j,(q j).re) := by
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
      0≤a*‖q j‖^2+((γ+1)*a-1)*(q j).re+γ*‖ζ j‖-(γ+1) := by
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
    have ss := variable_floor_scalar ha hγ hg t0 t1 lr ur p0 p1
    rwa [tr] at ss
  have H := Finset.sum_le_sum (s:=Finset.univ) fun j _ => point j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_const_zero] at H
  dsimp only
  nlinarith only [H,mul_le_mul_of_nonneg_left sumH (by linarith only [hγ] : 0≤γ)]

end Borcea


