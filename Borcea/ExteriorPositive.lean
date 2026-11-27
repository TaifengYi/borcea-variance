import Borcea.ExteriorPhaseIntegral

namespace Borcea

private lemma rescale_radial (F : ℝ → ℂ) (a : ℝ) :
    (a:ℂ)*(∫ t : ℝ in 0..1, F (a*t)) = ∫ u : ℝ in 0..a, F u := by
  simpa only [Complex.real_smul, mul_zero,mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) F a

private lemma radial_direct {m : ℕ} (q : Fin m → ℂ) (a : ℝ) :
    let V := fun u : ℝ => ∏ j, (1-(u:ℂ)*q j)
    let J := fun j : Fin m => fun u : ℝ => (u:ℂ)*∏ k ∈ Finset.univ.erase j, (1-(u:ℂ)*q k)
    1 = V a + (∑ j, q j)*(∫ u : ℝ in 0..a, V u) +
      ∑ j, q j^2*(∫ u : ℝ in 0..a, J j u) := by
  classical
  let V := fun u : ℝ => ∏ j, (1-(u:ℂ)*q j)
  let J := fun j : Fin m => fun u : ℝ => (u:ℂ)*∏ k ∈ Finset.univ.erase j, (1-(u:ℂ)*q k)
  change 1 = V a + _ * (∫ u : ℝ in 0..a, V u) + ∑ j, _ * (∫ u : ℝ in 0..a, J j u)
  have he := marked_integral_remainder q (a:ℂ)
  have hv : (∫ t : ℝ in 0..1, ∏ j, (1-(a:ℂ)*q j*(t:ℂ))) = ∫ t : ℝ in 0..1, V (a*t) := by
    apply intervalIntegral.integral_congr; intro t _
    dsimp [V]; push_cast
    apply Finset.prod_congr rfl; intros; ring
  rw [hv] at he
  have hi : (a:ℂ)^2 * (∫ t : ℝ in 0..1, (t:ℂ)* ∑ j, q j^2*
      ∏ k ∈ Finset.univ.erase j, (1-(a:ℂ)*q k*(t:ℂ))) =
      ∑ j, q j^2*(∫ u : ℝ in 0..a, J j u) := by
    rw [← intervalIntegral.integral_const_mul]
    have hc (j : Fin m) : Continuous (fun t : ℝ => q j^2*((a:ℂ)*J j (a*t))) := by dsimp [J]; fun_prop
    calc
      _ = ∫ t : ℝ in 0..1, ∑ j, q j^2*((a:ℂ)*J j (a*t)) := by
        apply intervalIntegral.integral_congr; intro t _
        dsimp [J]; push_cast
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        have h : (∏ k ∈ Finset.univ.erase j, (1-(a:ℂ)*q k*(t:ℂ))) =
            ∏ k ∈ Finset.univ.erase j, (1-(a:ℂ)*(t:ℂ)*q k) := by
          apply Finset.prod_congr rfl; intros; ring
        rw [h]; ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _)]
        apply Finset.sum_congr rfl; intro j _
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, rescale_radial]
  rw [hi] at he
  have h := rescale_radial V a
  change 1 = V a + _ + _ at he
  linear_combination he + (∑ j, q j)*h

private lemma marked_exp_outer {a : ℝ} (ha : 6 ≤ a) : 2*Real.exp (1-a) ≤ 1/70 := by
  have h := Real.sum_le_exp_of_nonneg (x:=(5:ℝ)) (by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have h5 : (140:ℝ) ≤ Real.exp (a-1) := (by linarith : (140:ℝ) ≤ Real.exp 5).trans
    (Real.exp_le_exp.mpr (by linarith))
  rw [show 1-a = -(a-1) by ring,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- A weighted bound on each singly omitted integral excludes an exterior violation. -/
theorem exterior_positive_of_omitted_bound_300 {n : ℕ} (hN : 300≤n) (z : Fin n → ℂ) (i : Fin n) {a : ℝ}
    (ha : 6 ≤ a) (hmark : z i = (a:ℂ)) (hmean : ∑ j, ‖z j‖ = n)
    (htest : (∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w) →
      ∀ w ∈ (rootPoly z).derivative.roots,
      (((rootPoly z).derivative.roots.map (fun t => ‖((a:ℂ)-t)⁻¹‖^2)).sum) *
        ‖∫ u : ℝ in 0..a,(u:ℂ)*(((rootPoly z).derivative.roots.erase w).map
          (fun t => 1-(u:ℂ)/((a:ℂ)-t))).prod‖ ≤ 9831/10000) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 := by
  classical
  have hn : 2≤n := by omega
  by_contra! hnone
  have sep (w : ℂ) (hw : (rootPoly z).derivative.eval w = 0) : 1 ≤ dist (a:ℂ) w := by
    simpa [hmark] using (hnone w hw).le
  let s := (rootPoly z).derivative.roots
  let K := ((n:ℝ)-1)/a
  let C := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
  have hap : 0 < a := by linarith
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < C := by
    have f := (angular_trace_floor hn z hap hmean sep).1
    change (n:ℝ)-1 ≤ (1+a)^2*C at f
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+a)) h]
  have hsn : (s.card:ℝ) = (n:ℝ)-1 := by
    dsimp [s]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]
    simp [rootPoly,Nat.cast_sub (by omega : 1 ≤ n)]
  obtain ⟨v,henum⟩ := BorceaVariance.multiset_fin_enumeration s
  let m := s.card
  let q (j : Fin m) := ((a:ℂ)-v j)⁻¹
  have hl : (Finset.univ : Finset (Fin m)).val.map v = s := by
    rw [Finset.val_univ_fin,Multiset.map_coe,← List.ofFn_eq_map]; exact henum
  have hp (F : ℂ → ℂ) : (∏ j, F (v j)) = (s.map F).prod := by
    conv_rhs => rw [← hl,Multiset.map_map]
    rfl
  have hs {α : Type} [AddCommMonoid α] (F : ℂ → α) : (∑ j, F (v j)) = (s.map F).sum := by
    conv_rhs => rw [← hl,Multiset.map_map]
    rfl
  have ho (j : Fin m) (F : ℂ → ℂ) : (∏ k ∈ Finset.univ.erase j, F (v k)) = ((s.erase (v j)).map F).prod := by
    rw [← hl,← Multiset.map_erase_of_mem v _ (Finset.mem_univ_val j),Multiset.map_map]; rfl
  have hv (j : Fin m) : v j ∈ s := hl ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  let V := fun u : ℝ => ∏ j, (1-(u:ℂ)*q j)
  let J := fun j : Fin m => fun u : ℝ => (u:ℂ)*∏ k ∈ Finset.univ.erase j, (1-(u:ℂ)*q k)
  have hvp (u : ℝ) : V u = (s.map (fun w => 1-(u:ℂ)/((a:ℂ)-w))).prod := by
    simpa [V,q,div_eq_mul_inv] using hp (fun w => 1-(u:ℂ)/((a:ℂ)-w))
  have hjp (j : Fin m) (u : ℝ) : J j u = (u:ℂ)*((s.erase (v j)).map
      (fun w => 1-(u:ℂ)/((a:ℂ)-w))).prod := by
    dsimp [J,q]; simp only [div_eq_mul_inv]; rw [ho j (fun w => 1-(u:ℂ)*((a:ℂ)-w)⁻¹)]
  have hmass : (∑ j, ‖q j‖^2) = C := hs (fun w => ‖((a:ℂ)-w)⁻¹‖^2)
  have hO (j : Fin m) : C*‖∫ u : ℝ in 0..a, J j u‖ ≤ 9831/10000 := by
    simp_rw [hjp]
    exact htest sep (v j) (hv j)
  have hterm : ‖∑ j, q j^2*(∫ u : ℝ in 0..a, J j u)‖ ≤ 9831/10000 := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,norm_pow]
    apply (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hc).mpr (by simpa only [mul_comm C] using hO j)) (sq_nonneg ‖q j‖))).trans
    rw [← Finset.sum_mul,hmass,mul_div_cancel₀ _ hc.ne']
  have h1 : (300:ℝ) ≤ n := by exact_mod_cast hN
  have hb : ‖V a‖ ≤ 1/1000 := by
    rw [hvp]
    have h := (exterior_bulk_decay hn z ha (by linarith : 3/2 ≤ a) le_rfl hmean sep).1
    rw [div_self hap.ne',mul_one,neg_mul,Real.exp_neg,inv_eq_one_div] at h
    apply h.trans (one_div_le_one_div_of_le (by norm_num) _)
    have hpow := Real.sum_le_exp_of_nonneg (x:=(8:ℝ)) (by norm_num) 9
    norm_num [Finset.sum_range_succ,Nat.factorial] at hpow
    exact (by linarith : (1000:ℝ)≤Real.exp 8).trans (Real.exp_le_exp.mpr (by linarith))
  have hq (j : Fin m) : a*‖q j‖ ≤ 1+‖v j‖ := by
    let d := ‖(a:ℂ)-v j‖
    have hd : 1 ≤ d := by simpa only [dist_eq_norm] using sep (v j) (Polynomial.isRoot_of_mem_roots (hv j))
    have hTriangle : a ≤ d+‖v j‖ := by
      simpa [d,abs_of_nonneg hap.le] using norm_sub_le_norm_sub_add_norm_sub (a:ℂ) (v j) (0:ℂ)
    dsimp [q]; rw [norm_inv,← div_eq_mul_inv,div_le_iff₀ (by change 0<d; linarith)]
    change a ≤ (1+‖v j‖)*d
    nlinarith only [hTriangle, mul_le_mul_of_nonneg_right hd (norm_nonneg (v j))]
  have hqsum : a*‖∑ j,q j‖ ≤ 2*(n:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hap.le).trans
    have hnrm := critical_convex_average hn z (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
      (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
    rw [hmean,div_self (by linarith : (n:ℝ) ≠ 0), div_le_one (by linarith)] at hnrm
    change (s.map norm).sum ≤ (n:ℝ)-1 at hnrm
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hq j)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,hs norm] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    change _ ≤ (s.card:ℝ)+_ at h
    linarith
  have hvc : (n:ℝ)*‖∫ t : ℝ in 0..1, V (a*t)‖ ≤ Real.exp (1-a) := by
    have h := exterior_primitive_bound hn z i 0 (by rw [hmark]; exact_mod_cast hap.ne')
      (by simpa only [dist_zero_right] using hmean) (fun w hw => hmark ▸ sep w hw)
    rw [hmark,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hap.le] at h
    convert h using 3
    apply intervalIntegral.integral_congr; intro t _
    change V (a*t) = (s.map (fun w => 1+((a:ℂ)-w)⁻¹*((0-(a:ℂ))*(t:ℂ)))).prod
    rw [hvp]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro w _
    push_cast
    ring
  have hlinear : ‖(∑ j, q j)*(∫ u : ℝ in 0..a, V u)‖ ≤ 1/70 := by
    rw [← rescale_radial V a,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hap.le]
    nlinarith only [mul_le_mul_of_nonneg_right hqsum (norm_nonneg (∫ t : ℝ in 0..1,V (a*t))),
      hvc,marked_exp_outer ha]
  have he := radial_direct q a
  change 1 = V a + (∑ j,q j)*(∫ u : ℝ in 0..a,V u) + ∑ j,q j^2*(∫ u : ℝ in 0..a,J j u) at he
  have hn1 := congrArg norm he
  rw [norm_one] at hn1
  have htri := (norm_add_le (V a + (∑ j,q j)*(∫ u : ℝ in 0..a,V u))
    (∑ j,q j^2*(∫ u : ℝ in 0..a,J j u))).trans (add_le_add_left (norm_add_le _ _) _)
  linarith only [hn1,htri,hlinear,hb,hterm]

theorem exterior_positive_of_omitted_bound {n : ℕ} (hN : 2101≤n) (z : Fin n → ℂ) (i : Fin n) {a : ℝ}
    (ha : 6 ≤ a) (hmark : z i = (a:ℂ)) (hmean : ∑ j, ‖z j‖ = n)
    (htest : (∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w) →
      ∀ w ∈ (rootPoly z).derivative.roots,
      (((rootPoly z).derivative.roots.map (fun t => ‖((a:ℂ)-t)⁻¹‖^2)).sum) *
        ‖∫ u : ℝ in 0..a,(u:ℂ)*(((rootPoly z).derivative.roots.erase w).map
          (fun t => 1-(u:ℂ)/((a:ℂ)-t))).prod‖ ≤ 9831/10000) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 :=
  exterior_positive_of_omitted_bound_300 (by omega) z i ha hmark hmean htest

/-- A marked root at a≥6 cannot have all critical distances larger than one
when (n−1)/a≥350 and its real reciprocal drift is at least 1/40.
Both the segment and all integrated critical factors come from the polynomial. -/
theorem exterior_positive_drift {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n) {a : ℝ}
    (ha : 6 ≤ a) (hmark : z i = (a:ℂ)) (hK : 350 ≤ ((n:ℝ)-1)/a)
    (hmean : ∑ j, ‖z j‖ = n)
    (hdrift : (((n:ℝ)-1)/a)/40 ≤ ((rootPoly z).derivative.roots.map
      (fun v => (((a:ℂ)-v)⁻¹).re)).sum) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 := by
  have hh := (le_div_iff₀ (by linarith : 0<a)).mp hK
  have hN : 2101≤n := by exact_mod_cast (show (2101:ℝ)≤n by linarith)
  apply exterior_positive_of_omitted_bound hN z i ha hmark hmean
  intro sep w hw
  exact exterior_phase_integral hn z ha hK hmean sep hdrift w hw

end Borcea
