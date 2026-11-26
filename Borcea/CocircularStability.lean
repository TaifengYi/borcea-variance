import Borcea.LargeDegree
import Mathlib.Algebra.Order.Chebyshev

namespace Borcea
open Polynomial

private lemma projected_sum (s : Multiset ℂ) (a : ℂ) :
    (a*(s.map (fun w => 1/(a-w))).sum).re = (s.map (fun w => (a/(a-w)).re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih => simp only [Multiset.map_cons,Multiset.sum_cons,mul_add,Complex.add_re,ih,mul_one_div]

private lemma sum_affine_bound (s : Multiset ℂ) (f g : ℂ → ℝ) (b k : ℝ)
    (h : ∀ w ∈ s, f w ≤ b+k*g w) :
    (s.map f).sum ≤ (s.card:ℝ)*b+k*(s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have hs := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    linarith

private lemma radial_defect (a z : ℂ) (hne : a-z ≠ 0) :
    1-2*(a/(a-z)).re = (‖z‖^2-‖a‖^2)/‖a-z‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.div_re]
  field_simp [(Complex.normSq_pos.mpr hne).ne']
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

/-- If all critical points clear the open unit disk at the mark, small excess
of the ordinary squared radii and marked pair separation control the entire
critical family, with multiplicity. -/
private theorem near_circle_projected_bounds {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (hr : ∀ j, ‖z j‖^2 ≤ ‖z i‖^2+ε) (hsep : ∀ j, j ≠ i → d ≤ dist (z i) (z j))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    (((rootPoly z).derivative.roots.map (fun w => ‖w/(z i-w)‖^2)).sum) ≤
      ((n-1:ℕ):ℝ)*(‖z i‖^2-1+2*ε/d^2) ∧
      ((n-1:ℕ):ℝ)*(1-ε/d^2) ≤ ((rootPoly z).derivative.roots.map (fun w => (z i/(z i-w)).re)).sum := by
  classical
  let a := z i
  let D := (rootPoly z).derivative
  let Q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (X-C (z j))
  have hP : rootPoly z = (X-C a)*Q :=
    (Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i)).symm
  have he : D.eval a = Q.eval a := by simp [D,hP,derivative_mul]
  have hd0 : D.eval a ≠ 0 := by intro h; have hh := hf a h; simp only [a,dist_self] at hh; linarith
  have hq0 : Q.eval a ≠ 0 := he ▸ hd0
  have hD' : D.derivative.eval a = 2*Q.derivative.eval a := by simp [D,hP,derivative_mul,two_mul]
  have hQcard : Q.roots.card = n-1 := by rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots]; simp [Q]
  have hDcard : D.roots.card = n-1 := by rw [← (IsAlgClosed.splits D).natDegree_eq_card_roots]; simp [D,rootPoly]
  let G (t : ℂ) := (a/(a-t)).re
  have htrace : (D.roots.map G).sum = 2*(Q.roots.map G).sum := by
    dsimp only [G]
    rw [← projected_sum, ← projected_sum,
      ← (IsAlgClosed.splits D).eval_derivative_div_eval_of_ne_zero hd0,
      ← (IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero hq0,he,hD']
    rw [show a*(2*Q.derivative.eval a/Q.eval a) = 2*(a*(Q.derivative.eval a/Q.eval a)) by ring]
    simp
  have hQ := sum_affine_bound Q.roots (fun _ => 1) G (ε/d^2) 2 (by
    intro t ht
    have hroot := Polynomial.isRoot_of_mem_roots ht
    have hne : a-t ≠ 0 := fun e => hq0 ((sub_eq_zero.mp e).symm ▸ hroot)
    change (∏ j ∈ Finset.univ.erase i, (X-C (z j))).eval t = 0 at hroot
    simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,sub_eq_zero] at hroot
    obtain ⟨j,hj,rfl⟩ := hroot
    have hδ := hsep j (Finset.mem_erase.mp hj).1
    rw [dist_eq_norm] at hδ
    change d ≤ ‖a-z j‖ at hδ
    have H := div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by simpa [a,add_comm] using hr j))
      (sq_nonneg ‖a-z j‖)
    have H' := div_le_div_of_nonneg_left hε (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hδ 2)
    have hh := (radial_defect a (z j) hne).trans_le (H.trans H')
    dsimp [G]; linarith)
  have hD := sum_affine_bound D.roots (fun w => ‖w/(a-w)‖^2) G (1+‖a‖^2) (-2) (by
    intro w hw
    have hw' := hf w (Polynomial.isRoot_of_mem_roots hw)
    rw [dist_eq_norm] at hw'
    change 1 ≤ ‖a-w‖ at hw'
    have hn : a-w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw')
    have hratio : ‖a/(a-w)‖ ≤ ‖a‖ := by
      rw [norm_div]; exact div_le_self (norm_nonneg _) hw'
    have hs := pow_le_pow_left₀ (norm_nonneg _) hratio 2
    rw [show w/(a-w) = a/(a-w)-1 by field_simp; ring, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    simp only [map_one,mul_one,Complex.normSq_eq_norm_sq]
    dsimp [G]; linarith)
  simp only [Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_one,hQcard] at hQ
  rw [hDcard,htrace] at hD
  change ((n-1:ℕ):ℝ) ≤ ((n-1:ℕ):ℝ)*(ε/d^2)+2*(Q.roots.map G).sum at hQ
  constructor
  swap
  · change _ ≤ (D.roots.map G).sum
    rw [htrace]; linarith only [hQ]
  change (D.roots.map (fun w => ‖w/(a-w)‖^2)).sum ≤ ((n-1:ℕ):ℝ)*(‖a‖^2-1+2*ε/d^2)
  calc
    _ ≤ _ := hD
    _ ≤ ((n-1:ℕ):ℝ)*(1+‖a‖^2)-2*(((n-1:ℕ):ℝ)-((n-1:ℕ):ℝ)*(ε/d^2)) := by linarith only [hQ]
    _ = _ := by ring

theorem near_circle_critical_energy {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (hr : ∀ j, ‖z j‖^2 ≤ ‖z i‖^2+ε) (hsep : ∀ j, j ≠ i → d ≤ dist (z i) (z j))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    (((rootPoly z).derivative.roots.map (fun w => ‖w/(z i-w)‖^2)).sum) ≤
      ((n-1:ℕ):ℝ)*(‖z i‖^2-1+2*ε/d^2) :=
  (near_circle_projected_bounds z i hε hd hr hsep hf).1

theorem near_circle_critical_projection {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (hr : ∀ j, ‖z j‖^2 ≤ ‖z i‖^2+ε) (hsep : ∀ j, j ≠ i → d ≤ dist (z i) (z j))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ((n-1:ℕ):ℝ)*(1-ε/d^2) ≤ ((rootPoly z).derivative.roots.map (fun w => (z i/(z i-w)).re)).sum :=
  (near_circle_projected_bounds z i hε hd hr hsep hf).2

/-- A root-polynomial exclusion for the near-circle slab. The two derivative
values can be evaluated using only the ordinary roots. -/
theorem critical_in_unit_disk_of_radial_derivative {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (hr : ∀ j, ‖z j‖^2 ≤ ‖z i‖^2+ε) (hsep : ∀ j, j ≠ i → d ≤ dist (z i) (z j))
    (htest : (‖z i‖^2-1+2*ε/d^2)^(n-1) <
      (‖(rootPoly z).derivative.eval 0‖/‖(rootPoly z).derivative.eval (z i)‖)^2) :
    ∃ w, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w < 1 := by
  classical
  by_contra! hf
  let a := z i
  let S := (rootPoly z).derivative.roots
  let H := S.map (fun w => ‖w/(a-w)‖^2)
  have hS : S.card = n-1 := by
    rw [show S = _ from rfl, ← (IsAlgClosed.splits (rootPoly z).derivative).natDegree_eq_card_roots]
    simp [rootPoly]
  have hH : H.card = n-1 := by simp [H,hS]
  have hn' : 0 < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have sum_bound := near_circle_critical_energy z i hε hd hr hsep hf
  change H.sum ≤ _ at sum_bound
  have hμ : H.sum/((n-1:ℕ):ℝ) ≤ ‖z i‖^2-1+2*ε/d^2 :=
    (div_le_iff₀ hn').2 (by rw [mul_comm]; exact sum_bound)
  have hpos (x) (hx : x ∈ H.toEnumFinset) : 0 ≤ x.1 := by
    obtain ⟨w,_,he⟩ := Multiset.mem_map.mp (H.mem_of_mem_toEnumFinset hx)
    rw [← he]; positivity
  have hAM := prod_le_mean_pow H.toEnumFinset Prod.fst (by rw [Multiset.card_toEnumFinset,hH]; omega) hpos
  have hmean : 0 ≤ H.sum/((n-1:ℕ):ℝ) := by
    rw [H.sum_eq_sum_toEnumFinset]; exact div_nonneg (Finset.sum_nonneg hpos) hn'.le
  rw [← H.prod_eq_prod_toEnumFinset, ← H.sum_eq_sum_toEnumFinset,Multiset.card_toEnumFinset,hH] at hAM
  have hbound := hAM.trans (pow_le_pow_left₀ hmean hμ (n-1))
  have hprod : H.prod = (‖(rootPoly z).derivative.eval 0‖/‖(rootPoly z).derivative.eval a‖)^2 := by
    rw [norm_derivative_eq_critical_product, norm_derivative_eq_critical_product]
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [mul_div_mul_left _ _ hnR]
    simp only [H,S,norm_div,Multiset.prod_map_pow,Multiset.prod_map_div,dist_eq_norm,zero_sub,norm_neg]
  exact (not_lt_of_ge (hprod ▸ hbound)) htest

private lemma enum_sum (s : Multiset ℂ) (f : ℂ → ℝ) :
    (s.map f).sum = ∑ k ∈ s.toEnumFinset, f k.1 := by
  classical
  change (s.map f).sum = (s.toEnumFinset.val.map (f ∘ Prod.fst)).sum
  rw [← Multiset.map_map,Multiset.map_toEnumFinset_fst]

private lemma enum_prod (s : Multiset ℂ) (f : ℂ → ℝ) :
    (s.map f).prod = ∏ k ∈ s.toEnumFinset, f k.1 := by
  classical
  change (s.map f).prod = (s.toEnumFinset.val.map (f ∘ Prod.fst)).prod
  rw [← Multiset.map_map,Multiset.map_toEnumFinset_fst]

/-- The same hypotheses control the marked derivative ratio at every complex
test point. In particular this can detect angular asymmetry even when the
derivative vanishes at the centroid. -/
theorem near_circle_derivative_profile {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d) (hr : ∀ j, ‖z j‖^2 ≤ ‖z i‖^2+ε)
    (hsep : ∀ j, j ≠ i → d ≤ dist (z i) (z j))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) (t : ℂ) :
    ‖(rootPoly z).derivative.eval t‖ / ‖(rootPoly z).derivative.eval (z i)‖ ≤
      (‖t‖+Real.sqrt (‖z i‖^2-1+2*ε/d^2))^(n-1) := by
  classical
  let S := (rootPoly z).derivative.roots
  let T := S.toEnumFinset
  let u (k : ℂ × ℕ) := ‖k.1/(z i-k.1)‖
  let v (k : ℂ × ℕ) := ‖(t-k.1)/(z i-k.1)‖
  let B := ‖z i‖^2-1+2*ε/d^2
  have hcard : T.card = n-1 := by
    rw [show T = _ from rfl,Multiset.card_toEnumFinset,show S = _ from rfl,
      ← (IsAlgClosed.splits (rootPoly z).derivative).natDegree_eq_card_roots]; simp [rootPoly]
  have hm : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hE := near_circle_critical_energy z i hε hd hr hsep hf
  rw [enum_sum, ← hcard] at hE
  change (∑ k ∈ T, (u k)^2) ≤ (T.card:ℝ)*B at hE
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hE) hm
  have hsum : ∑ k ∈ T, u k ≤ (T.card:ℝ)*Real.sqrt B := by
    have h₁ := (sq_sum_le_card_mul_sum_sq (s:=T) (f:=u)).trans (mul_le_mul_of_nonneg_left hE hm.le)
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,Real.sq_sqrt hB]
    linarith only [h₁]
  have hratio (k) (hk : k ∈ T) : v k ≤ ‖t‖+u k := by
    have h := hf k.1 (Polynomial.isRoot_of_mem_roots (S.mem_of_mem_toEnumFinset hk))
    rw [dist_eq_norm] at h
    calc
      v k = ‖t-k.1‖/‖z i-k.1‖ := norm_div _ _
      _ ≤ (‖t‖+‖k.1‖)/‖z i-k.1‖ := div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ _ := by rw [add_div]; exact add_le_add (div_le_self (norm_nonneg _) h) (norm_div _ _).ge
  have hsum' := Finset.sum_le_sum hratio
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum'
  have hav : (∑ k ∈ T, v k)/(T.card:ℝ) ≤ ‖t‖+Real.sqrt B := by
    apply (div_le_iff₀ hm).2; linarith only [hsum,hsum']
  have ham := prod_le_mean_pow T v (by omega) (fun _ _ => norm_nonneg _)
  have hh := ham.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hm.le) hav T.card)
  rw [hcard] at hh
  have hprod : (∏ k ∈ T, v k) = ‖(rootPoly z).derivative.eval t‖/‖(rootPoly z).derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product,norm_derivative_eq_critical_product,
      mul_div_mul_left _ _ (by exact_mod_cast (show n ≠ 0 by omega))]
    change (∏ k ∈ S.toEnumFinset, ‖(t-k.1)/(z i-k.1)‖) = _
    rw [← enum_prod S (fun w => ‖(t-w)/(z i-w)‖)]
    simp only [S,norm_div,Multiset.prod_map_div,dist_eq_norm]
  exact hprod ▸ hh

/-- On the unit circle, equality in the marked disk estimate forces a rotated
regular polygon. No centroid hypothesis or restriction on multiplicities is
required. -/
theorem rootPoly_eq_regular_of_cocircular_clearance {n : ℕ}
    (z : Fin n → ℂ) (i : Fin n) (hr : ∀ j, ‖z j‖ = 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    rootPoly z = X^n-C ((z i)^n) := by
  classical
  let a := z i
  let P := rootPoly z
  let S := P.derivative.roots
  have hd : P.derivative.eval a ≠ 0 := by intro h; have hh := hf a h; simp only [a,dist_self] at hh; linarith
  have himp (j : Fin n) (hj : j ≠ i) : a ≠ z j := by
    intro he
    apply hd
    rw [show P = rootPoly z from rfl,show a=z i from rfl,derivative_eval_mark]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (sub_eq_zero.mpr he)
  let K := insert (1:ℝ) ((Finset.univ.erase i).image (fun j => dist a (z j)))
  have hK : K.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let d := K.min' hK
  have hdpos : 0 < d := by
    have hm := K.min'_mem hK
    rcases Finset.mem_insert.mp hm with e|h
    · change d = 1 at e; rw [e]; norm_num
    · obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp h
      change dist a (z j) = d at hj'; rw [← hj']; exact dist_pos.mpr (himp j (Finset.mem_erase.mp hj).1)
  have hsep (j : Fin n) (hj : j ≠ i) : d ≤ dist a (z j) :=
    K.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)))
  have hE := near_circle_critical_energy z i (ε:=0) (by norm_num) hdpos (by simp [hr]) hsep hf
  simp only [hr,one_pow,sub_self,mul_zero,zero_div,add_zero] at hE
  have hcard : S.card = n-1 := by
    rw [show S = _ from rfl,← (IsAlgClosed.splits P.derivative).natDegree_eq_card_roots]; simp [P,rootPoly]
  have hall : S = Multiset.replicate (n-1) (0:ℂ) := by
    rw [← hcard]; apply Multiset.eq_replicate_card.mpr
    intro w hw
    let u (w : ℂ) := ‖w/(a-w)‖^2
    change (S.map u).sum ≤ 0 at hE
    rw [enum_sum] at hE
    have hmem : (w,0) ∈ S.toEnumFinset := (S.mem_toEnumFinset _).2 (Multiset.count_pos.mpr hw)
    have hh := (Finset.single_le_sum (fun (k : ℂ × ℕ) _ => sq_nonneg ‖k.1/(a-k.1)‖) hmem).trans hE
    have hw' := hf w (Polynomial.isRoot_of_mem_roots hw)
    have hne : a-w ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (zero_lt_one.trans_le hw'))
    exact (div_eq_zero_iff.mp (norm_eq_zero.mp (by nlinarith only [hh,norm_nonneg (w/(a-w))] : ‖w/(a-w)‖=0))).resolve_right hne
  have hdeg : P.natDegree=n := by simp [P,rootPoly]
  have hmonic : P.Monic := Polynomial.monic_prod_X_sub_C z _
  have hlead : P.derivative.leadingCoeff = (n:ℂ) := by simp [leadingCoeff_derivative,hdeg,hmonic.leadingCoeff]
  have hder := (IsAlgClosed.splits P.derivative).eq_prod_roots
  change P.derivative = C P.derivative.leadingCoeff*(S.map (fun w => X-C w)).prod at hder
  simp only [hall,hlead,Multiset.map_replicate,map_zero,sub_zero,Multiset.prod_replicate] at hder
  have hconst : (P-X^n).derivative = 0 := by rw [derivative_sub,derivative_X_pow,hder,sub_self]
  have h := eq_C_of_derivative_eq_zero hconst
  have ha : P.eval a = 0 := by
    simp only [P,a,rootPoly,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]
    exact ⟨i,sub_self _⟩
  have he := congrArg (Polynomial.eval a) h
  simp only [eval_sub,ha,zero_sub,eval_pow,eval_X,eval_C] at he
  rw [← he,map_neg] at h
  change P = X^n-C (a^n)
  linear_combination h

end Borcea
