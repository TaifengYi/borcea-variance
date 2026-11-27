import Borcea.ExteriorSmall

namespace Borcea

/-- The drift-dependent constraints on the scaled second moment used in the
exterior signed-drift certificate. -/
theorem exterior_signed_moment_bounds {n : ℕ} (hn : 2≤n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6≤a) (hmean : ∑ i, ‖z i‖=n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots
    let K := ((n:ℝ)-1)/a
    let q := fun w : ℂ => ((a:ℂ)-w)⁻¹
    let d := (s.map (fun w => (q w).re)).sum/K
    let k := (s.map (fun w => ‖q w‖^2)).sum/K
    let J := (s.map (fun w => (q w).im^2)).sum/K
    0≤d ∧ d≤2 ∧ k≤1+d/a ∧ (1-d)^2≤k+2/a ∧ J≤k ∧ J≤(2+2/a)*d := by
  classical
  intro s K q d k J
  have hnR : 2≤(n:ℝ) := by exact_mod_cast hn
  have hap : 0<a := by linarith
  have hK : 0<K := div_pos (by linarith) hap
  let m := s.card
  have hmc : (m:ℝ)=(n:ℝ)-1 := by
    dsimp [m,s]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]
    simp [rootPoly,Nat.cast_sub (by omega : 1≤n)]
  have hm : 0<(m:ℝ) := by linarith
  have haK : a*K=m := by dsimp only [K]; rw [←hmc]; field_simp
  obtain ⟨v,hv⟩ := BorceaVariance.multiset_fin_enumeration s
  have hs {α : Type} [AddCommMonoid α] (F : ℂ→α) : (s.map F).sum=∑ j,F (v j) := by
    calc
      _ = (((List.ofFn v : List ℂ) : Multiset ℂ).map F).sum :=
        congrArg (fun t : Multiset ℂ => (t.map F).sum) hv.symm
      _ = _ := by simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  let Q (j : Fin m) := q (v j)
  have hnorm := critical_convex_average hn z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean,div_self (by linarith : (n:ℝ)≠0),div_le_one (by linarith)] at hnorm
  change (s.map norm).sum≤(n:ℝ)-1 at hnorm
  rw [hs,←hmc] at hnorm
  have hd (j : Fin m) : 1≤‖(a:ℂ)-v j‖ := by
    rw [←dist_eq_norm]; apply hsep; apply Polynomial.isRoot_of_mem_roots
    change v j∈s; rw [←hv]; simp [List.mem_ofFn]
  have hq (j : Fin m) : ‖Q j‖≤1 := by
    dsimp [Q,q]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hd _)
  have hid (j : Fin m) : 1-(a:ℂ)*Q j = -(v j*Q j) := by
    have hne := norm_pos_iff.mp (zero_lt_one.trans_le (hd j))
    dsimp [Q,q]; field_simp; ring
  have hup (j : Fin m) : a*‖Q j‖^2 ≤ (Q j).re+‖v j‖ := by
    have e : a*‖Q j‖^2-(Q j).re=(v j).re*‖Q j‖^2 := by
      simp only [Q,q,Complex.inv_re,Complex.normSq_eq_norm_sq,norm_inv,
        Complex.sub_re,Complex.ofReal_re,div_eq_mul_inv,inv_pow]; ring
    have hh : ‖Q j‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2
    linarith only [e,mul_le_mul (Complex.re_le_norm (v j)) hh (sq_nonneg _) (norm_nonneg _)]
  have hl1 (j : Fin m) : a*‖Q j‖≤1+‖v j‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (a:ℂ) (v j) (0:ℂ)
    simp [abs_of_pos hap] at ht
    dsimp [Q,q]; rw [norm_inv,← div_eq_mul_inv,div_le_iff₀ (zero_lt_one.trans_le (hd j))]
    nlinarith only [ht,mul_le_mul_of_nonneg_right (hd j) (norm_nonneg (v j))]
  have hlo (j : Fin m) : ‖v j‖*‖Q j‖^2≤a*‖Q j‖^2+‖Q j‖ := by
    have h1 : ‖v j‖≤‖(a:ℂ)-v j‖+a := by
      have h := norm_sub_le_norm_sub_add_norm_sub (v j) (a:ℂ) (0:ℂ)
      simpa [norm_sub_rev,abs_of_pos hap] using h
    have h2 : ‖(a:ℂ)-v j‖*‖Q j‖^2=‖Q j‖ := by
      dsimp [Q,q]; rw [norm_inv]; field_simp [(zero_lt_one.trans_le (hd j)).ne']
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖Q j‖),h2]
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hup j)
  have l1 := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hl1 j)
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hlo j)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at upper l1 lower
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f:=fun j : Fin m => ‖v j‖) (g:=fun j => ‖v j‖*‖Q j‖^2) (r:=fun j => ‖v j‖*‖Q j‖)
    (fun j _ => norm_nonneg _) (fun j _ => by positivity) (fun j _ => le_of_eq (by ring))
  have hM : |(m:ℝ)-a*∑ j,(Q j).re| ≤ ∑ j,‖v j‖*‖Q j‖ := by
    have he : (m:ℝ)-a*∑ j,(Q j).re = ∑ j, (1-a*(Q j).re) := by simp [Finset.sum_sub_distrib,Finset.mul_sum]
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    have h := Complex.abs_re_le_norm (1-(a:ℂ)*Q j)
    conv_rhs at h => rw [hid,norm_neg,norm_mul]
    simpa using h
  have hM2 := pow_le_pow_left₀ (abs_nonneg _) hM 2
  rw [sq_abs] at hM2
  have hsum0 := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin m) _ => mul_nonneg (norm_nonneg (v j)) (sq_nonneg ‖Q j‖))
  have hM3 := hM2.trans (hCS.trans (mul_le_mul hnorm lower hsum0 hm.le))
  have hsumM : d*K=∑ j,(Q j).re := by dsimp only [d]; rw [div_mul_cancel₀ _ hK.ne',hs]
  have hsumW : k*K=∑ j,‖Q j‖^2 := by dsimp only [k]; rw [div_mul_cancel₀ _ hK.ne',hs]
  have hsumJ : J*K=∑ j,(Q j).im^2 := by dsimp only [J]; rw [div_mul_cancel₀ _ hK.ne',hs]
  have hangle := (angular_trace_floor hn z hap hmean hsep).2
  change a*(s.map (fun w => (q w).im^2)).sum≤2*(1+a)*(s.map (fun w => (q w).re)).sum at hangle
  rw [hs,hs,←hsumJ,←hsumM] at hangle
  have haD : 0≤d := by
    have hJ : 0≤J*K := hsumJ ▸ Finset.sum_nonneg (by intros; positivity)
    by_contra! hh
    nlinarith only [hangle,mul_nonneg hap.le hJ,
      mul_neg_of_pos_of_neg (show 0<2*(1+a) by linarith) (mul_neg_of_neg_of_pos hh hK)]
  have hD : d≤2 := by
    have hs1 := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_of_le_one_right (norm_nonneg (v j)) (hq j))
    have ht := (neg_le_abs ((m:ℝ)-a*∑ j,(Q j).re)).trans (hM.trans (hs1.trans hnorm))
    rw [←hsumM,←haK] at ht
    apply (mul_le_mul_iff_left₀ (mul_pos hap hK)).mp
    nlinarith only [ht]
  have hJu : J≤k := by
    apply (mul_le_mul_iff_left₀ hK).mp
    rw [hsumW,hsumJ]
    apply Finset.sum_le_sum; intro j _
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq_nonneg (Q j).re]
  refine ⟨haD,hD,?_,?_,hJu,?_⟩
  · calc
      k ≤ (a+d)/a := (le_div_iff₀ hap).mpr (by
        apply (mul_le_mul_iff_left₀ hK).mp
        rw [←hsumW,←hsumM] at upper
        nlinarith only [upper,hnorm,haK])
      _ = 1+d/a := by field_simp
  · rw [←hsumW,←hsumM] at hM3
    apply (mul_le_mul_iff_left₀ (mul_pos (sq_pos_of_pos hm) hap)).mp
    have hL : a*(∑ j,‖Q j‖)≤2*m := by linarith only [l1,hnorm]
    have HH := mul_le_mul_of_nonneg_right hM3 hap.le
    have HL := mul_le_mul_of_nonneg_left hL hm.le
    have he : (k+2/a)*((m:ℝ)^2*a)=k*(m:ℝ)^2*a+2*(m:ℝ)^2 := by field_simp
    rw [he]
    rw [←haK] at HH HL ⊢
    nlinarith only [HH,HL]
  · apply (mul_le_mul_iff_left₀ (mul_pos hap hK)).mp
    have he : ((2+2/a)*d)*(a*K)=2*(1+a)*(d*K) := by field_simp; ring
    rw [he]
    nlinarith only [hangle]

end Borcea
