import Borcea.EndpointBridgeFockBoxes300

namespace Borcea.CompactFock
open BorceaVariance
open scoped ComplexConjugate

set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
private theorem marked_nineteen_cell :
    priceFrom (18/100) (23/1000) (19/100) 300 (299*(19/100)^2)<1 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem marked_eighteen_cell :
    priceFrom (1/10) (1/25) (18/100) 328 (299*(19/100)^2)<1 := by decide +kernel

/-- Across the full compact inner annulus, the marked Fock probe forces mass above 10.7939. -/
theorem marked_tenth_mass_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    299*(19/100)^2 < (m:ℝ)*a^2 := by
  by_contra! bad
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  have h19 : a≤19/100 := by
    by_contra! hh
    nlinarith only [bad,mul_le_mul_of_nonneg_right hmR (sq_nonneg a),pow_lt_pow_left₀ hh (by norm_num : 0≤(19/100:ℝ)) (by decide : (2:ℕ)≠0)]
  by_cases h : a≤18/100
  · have hh := (compact_mass_thresholds hm v ζ hζ ha hA).2.2.2.2 h
    have hn : (328:ℝ)≤(m:ℝ)+1 := by
      by_contra! h₀
      have he := mul_le_mul (show (m:ℝ)≤327 by linarith only [h₀]) (pow_le_pow_left₀ v.radius_pos.le h 2) (sq_nonneg _) (by norm_num)
      nlinarith only [hh,he]
    apply exclude_from hm v ζ hζ (l:=1/10) (c:=1/25) (A:=18/100) (N:=328) (U:=299*(19/100)^2)
      (by norm_num) (by push_cast; exact ha) ha (by push_cast; exact h) (by norm_num)
      (by norm_num) (by push_cast; exact hn) (by push_cast; exact bad) (by norm_num) _ marked_eighteen_cell
    push_cast
    have he : 30≤((m:ℝ)+1)*a := by
      nlinarith only [mul_le_mul (show (300:ℝ)≤(m:ℝ)+1 by linarith only [hmR]) ha (by norm_num) (by positivity)]
    linarith only [h,one_div_le_one_div_of_le (by norm_num : 0<(30:ℝ)) he,
      one_div_le_one_div_of_le (by norm_num : 0<(299:ℝ)) hmR]
  · apply exclude_from hm v ζ hζ (l:=18/100) (c:=23/1000) (A:=19/100) (N:=300)
      (U:=299*(19/100)^2) (by norm_num) (by push_cast; linarith only [h]) ha (by push_cast; exact h19)
      (by norm_num) (by norm_num) (by push_cast; linarith only [hmR]) (by push_cast; exact bad)
      (by norm_num) _ marked_nineteen_cell
    push_cast
    have he : 54≤((m:ℝ)+1)*a := by
      have h₀ := mul_le_mul (show (300:ℝ)≤(m:ℝ)+1 by linarith only [hmR]) (le_of_not_ge h) (by norm_num) (by positivity)
      nlinarith only [h₀]
    linarith only [h19,one_div_le_one_div_of_le (by norm_num : 0<(54:ℝ)) he,
      one_div_le_one_div_of_le (by norm_num : 0<(299:ℝ)) hmR]

/-- The annulus through 0.19 is excluded at degree exactly 300. -/
theorem nineteen_hundredths_at_degree300 {z : Fin (299+1)→ℂ} {i : Fin (299+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ha : 1/10≤a) (hA : a≤19/100) (ζ : Fin 299→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) : False := by
  have h := marked_tenth_mass_floor (m:=299) le_rfl v ha (by linarith only [hA]) ζ hζ
  push_cast at h
  nlinarith only [h,pow_le_pow_left₀ v.radius_pos.le hA 2]

set_option maxHeartbeats 0 in
private theorem marked_determinant_cell :
    priceFrom (19/100) (21/1000) (1/5) 435 (299*(1/5)^2)<1 := by decide +kernel

/-- At degree 300, the entire remaining interval to radius one fifth
forces the product of the 299 critical distances below 29/20. -/
theorem degree300_fifth_determinant {z : Fin (299+1)→ℂ} {i : Fin (299+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin 299→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    (∏j,‖(a:ℂ)-ζ j‖) < 29/20 := by
  have h19 : 19/100<a := by
    by_contra! h
    exact nineteen_hundredths_at_degree300 v ha h ζ hζ
  by_contra! bad
  have hder : (435:ℝ) ≤ ‖(rootPoly z).derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product,←hζ,v.mark_eq]
    simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,
      Nat.cast_add,Nat.cast_one,dist_eq_norm,Function.comp_def]
    norm_num only [Nat.cast_ofNat]
    linarith only [bad]
  apply exclude_from_marked (m:=299) le_rfl v ζ hζ (l:=19/100) (c:=21/1000) (A:=1/5) (N:=435) (U:=299*(1/5)^2)
    (by norm_num) (by push_cast; exact h19.le) ha (by push_cast; exact hA) (by norm_num)
    (by norm_num) (by push_cast; exact hder) _ (by norm_num) _ marked_determinant_cell
  · push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.radius_pos.le hA 2) (by norm_num)
  · push_cast
    have he : 57≤((299:ℝ)+1)*a := by linarith only [h19]
    linarith only [hA,one_div_le_one_div_of_le (by norm_num : 0<(57:ℝ)) he]

/-- The signed trace and centroid are consequently confined to a narrow
range throughout the radius-one-fifth disk at degree 300 above radius 0.1. -/
theorem degree300_fifth_signed_bounds {z : Fin (299+1)→ℂ} {i : Fin (299+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin 299→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    9974/10000<secondMoment q ∧
      ‖(a:ℂ)-(∑j,z j)/300- conj (mean q)‖<51/20000 := by
  let D := ∏j,‖(a:ℂ)-ζ j‖
  have hfar j : 1≤‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by
      rw [←hζ]
      change ζ j ∈ List.ofFn ζ
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hD : 1≤D := Finset.one_le_prod fun j _=>hfar j
  have hu : D<29/20 := degree300_fifth_determinant v ha hA ζ hζ
  constructor
  · have h := (v.small_signed_trace (by decide) (by linarith only [hA]) ζ hζ).2.2
    have hd : ‖(rootPoly z).derivative.eval (z i)‖/((299:ℝ)+1)=D := by
      rw [norm_derivative_eq_critical_product,v.mark_eq,←hζ]
      simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,
        Nat.cast_add,Nat.cast_one,dist_eq_norm,Function.comp_def]
      change ((299:ℝ)+1)*D/((299:ℝ)+1)=D
      ring
    change (299:ℝ)*(1-secondMoment (reciprocalFamily a ζ))≤
      2*Real.log (‖(rootPoly z).derivative.eval (z i)‖/((299:ℝ)+1)) at h
    rw [hd] at h
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤3/8) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    have hl := (Real.log_le_iff_le_exp (by linarith only [hD] : 0<D)).mpr
      (hu.le.trans (by linarith only [he] : (29/20:ℝ)≤Real.exp (3/8)))
    linarith only [h,hl]
  · have hc := signed_centroid_defect (by decide : 0<299) z ζ hζ a hfar
    change (299:ℝ)*‖(a:ℂ)-(∑j,z j)/((299:ℂ)+1)-conj (mean (reciprocalFamily a ζ))‖≤D-D⁻¹ at hc
    rw [show (299:ℂ)+1=300 by norm_num] at hc
    have hd := one_div_le_one_div_of_le (by linarith only [hD] : 0<D) hu.le
    rw [one_div D] at hd
    linarith only [hc,hu,hd]

set_option maxHeartbeats 0 in
private theorem lower_determinant_cells :
    priceFrom (19/100) (21/1000) (77/400) 330 (299*(77/400)^2)<1 ∧
    priceFrom (19/100) (21/1000) (39/200) 360 (299*(39/200)^2)<1 ∧
    priceFrom (19/100) (21/1000) (79/400) 398 (299*(79/400)^2)<1 := by decide +kernel

/-- The exact marked-radius ranges sharpen the determinant restriction towards 0.19. -/
theorem degree300_fifth_determinant_bands {z : Fin (299+1)→ℂ} {i : Fin (299+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ha : 1/10≤a) (ζ : Fin 299→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let D := ∏j,‖(a:ℂ)-ζ j‖
    (a≤77/400 → D<11/10) ∧ (a≤39/200 → D<6/5) ∧ (a≤79/400 → D<199/150) := by
  let D := ∏j,‖(a:ℂ)-ζ j‖
  have hd : ‖(rootPoly z).derivative.eval (z i)‖=300*D := by
    rw [norm_derivative_eq_critical_product,←hζ,v.mark_eq]
    simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,
      Nat.cast_add,Nat.cast_one,dist_eq_norm,Function.comp_def]
    change ((299:ℝ)+1)*D=300*D
    ring
  have h19 : 19/100<a := by
    by_contra! h
    exact nineteen_hundredths_at_degree300 v ha h ζ hζ
  have cell (A N : ℚ) (hA : a≤A) (hA1 : (A:ℝ)≤1/5) (hN : 0<(N:ℝ)) (hU : 299*A^2≤16)
      (hcheck : priceFrom (19/100) (21/1000) A N (299*A^2)<1) : D<(N:ℝ)/300 := by
    by_contra! bad
    apply exclude_from_marked (m:=299) le_rfl v ζ hζ (l:=19/100) (c:=21/1000) (A:=A) (N:=N) (U:=299*A^2) (hN:=hN)
    · norm_num
    · push_cast; exact h19.le
    · exact ha
    · exact hA
    · exact hA1
    · rw [hd]; linarith only [bad]
    · push_cast; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.radius_pos.le hA 2) (by norm_num)
    · exact hU
    · push_cast
      have he : 57≤((299:ℝ)+1)*a := by linarith only [h19]
      linarith only [hA,one_div_le_one_div_of_le (by norm_num : 0<(57:ℝ)) he]
    · exact hcheck
  refine ⟨?_,?_,?_⟩
  · intro h
    have hh := cell (77/400) 330 (by push_cast; exact h) (by norm_num) (by norm_num) (by norm_num) lower_determinant_cells.1
    norm_num at hh ⊢; exact hh
  · intro h
    have hh := cell (39/200) 360 (by push_cast; exact h) (by norm_num) (by norm_num) (by norm_num) lower_determinant_cells.2.1
    norm_num at hh ⊢; exact hh
  · intro h
    have hh := cell (79/400) 398 (by push_cast; exact h) (by norm_num) (by norm_num) (by norm_num) lower_determinant_cells.2.2
    norm_num at hh ⊢; exact hh

end Borcea.CompactFock
