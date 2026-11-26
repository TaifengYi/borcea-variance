import Borcea.FiniteBeta
import Borcea.ExteriorPair
import Borcea.ExteriorIntegral
import Borcea.CriticalMoments
import Mathlib.Data.Nat.Choose.Cast

namespace Borcea

/-- Cancellation of the two large binomial coefficients in a beta row.
Only rising products of length `j` remain. -/
theorem betaRadialCoeff_rising (H p l j : ℕ) (hl : l ≤ H) :
    betaRadialCoeff H p l j =
      (p.choose j : ℚ) * ((l+1).ascFactorial j : ℚ) / ((H+2).ascFactorial j : ℚ) := by
  have h₁ := Nat.factorial_mul_ascFactorial l j
  have h₂ := Nat.factorial_mul_ascFactorial (H+1) j
  have h₁' : (l.factorial:ℚ)*((l+1).ascFactorial j:ℚ) = (l+j).factorial := by exact_mod_cast h₁
  have h₂' : ((H:ℚ)+1)*(H.factorial:ℚ)*((H+2).ascFactorial j:ℚ) =
      ((H:ℚ)+j+1)*(H+j).factorial := by
    rw [show (H:ℚ)+1=(H+1:ℕ) by push_cast; ring,
      show (H:ℚ)+j+1=(H+j+1:ℕ) by push_cast; ring]
    exact_mod_cast (by simpa only [← Nat.factorial_succ,show H+1+j=H+j+1 by omega] using h₂ :
      (H+1)*H.factorial*(H+2).ascFactorial j=(H+j+1)*(H+j).factorial)
  have fac (k : ℕ) : (k.factorial:ℚ) ≠ 0 := by positivity
  have asc : ((H+2).ascFactorial j:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos H.succ j).ne'
  have hd : ((H:ℚ)+j+1) ≠ 0 := by positivity
  dsimp [betaRadialCoeff]
  rw [Nat.cast_choose ℚ hl, Nat.cast_choose ℚ (by omega : l+j ≤ H+j),
    show H+j-(l+j)=H-l by omega]
  push_cast
  field_simp [fac,asc,hd]
  linear_combination (p.choose j:ℚ) * ((H:ℚ)+1)* (H.factorial:ℚ) *
    ((H+2).ascFactorial j:ℚ) * (-h₁') +
    (p.choose j:ℚ) * (l.factorial:ℚ) *
      ((l+1).ascFactorial j:ℚ) * h₂'

private noncomputable def row (H p l : ℕ) (u : ℂ) :=
  ∑ j ∈ Finset.range (p+1), (betaRadialCoeff H p l j:ℂ)*(-u)^j

private theorem beta_row_scaled {H p l : ℕ} (hl : l ≤ H) {u : ℂ}
    (hu : ‖u‖ ≤ (2/5)*((H:ℝ)+2)) :
    ‖row H p l u‖ ≤ ∑ j ∈ Finset.range (p+1),
      (p.choose j:ℝ)*((l+1).ascFactorial j:ℝ)*(2/5)^j := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hd : ((H:ℝ)+2)^j ≤ ((H+2).ascFactorial j:ℝ) := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (H+2) j
  have hratio : ‖u‖^j ≤ (2/5:ℝ)^j*((H+2).ascFactorial j:ℝ) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hu j).trans
    rw [mul_pow]
    gcongr
  rw [betaRadialCoeff_rising _ _ _ _ hl,norm_mul,norm_pow,norm_neg]
  push_cast
  simp only [norm_div,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hratio (by positivity)).trans
  have ha : (0:ℝ) < ((H+2).ascFactorial j:ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos H.succ j
  exact le_of_eq (by field_simp)

private theorem beta_tail_bound {H p : ℕ} (hp : p ≤ 3) (b : Fin H → ℂ) {u : ℂ}
    (hu : ‖u‖ ≤ (2/5)*((H:ℝ)+2))
    (hb : ((∑ j, ‖b j‖)/(H:ℝ))*2^p ≤ 1/12) :
    ‖∑ l ∈ Finset.range H, betaSymmetric b (l+1)/(H.choose (l+1):ℂ)*row H p (l+1) u‖ ≤ 23/200 := by
  let x := (∑ j, ‖b j‖)/(H:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  change x*2^p ≤ 1/12 at hb
  have hc (l : ℕ) (hl : l ≤ H) :
      ‖betaSymmetric b l/(H.choose l:ℂ)‖ ≤ x^l := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hl),mul_comm]
    exact beta_coefficient_abs b l
  have hrow (l : ℕ) (hl : l ≤ H) : ‖row H p l u‖ ≤ 4*(2^p:ℝ)^l := by
    apply (beta_row_scaled hl hu).trans
    have hpow (k : ℕ) : k+1 ≤ 2^k := by induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    calc
      _ ≤ ∑ j ∈ Finset.range (p+1), ((p.choose j:ℝ)*(j.factorial:ℝ)*(2/5)^j)*((2^p:ℝ)^l) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjp : j ≤ p := by simpa using hj
        have ha : ((l+1).ascFactorial j:ℝ) ≤ (j.factorial:ℝ)*(2^p:ℝ)^l := by
          exact_mod_cast (Nat.ascFactorial_le_factorial_mul_pow (l+1) j).trans
            (Nat.mul_le_mul_left _ (by
              rw [← Nat.pow_mul,Nat.mul_comm p l,Nat.pow_mul]
              exact (Nat.pow_le_pow_left (hpow l) j).trans (Nat.pow_le_pow_right (by positivity) hjp)))
        calc
          _ ≤ (p.choose j:ℝ)*((j.factorial:ℝ)*(2^p:ℝ)^l)*(2/5)^j := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        interval_cases p <;> norm_num [Finset.sum_range_succ,Nat.choose,Nat.factorial]
  cases H with
  | zero => norm_num
  | succ H =>
    rw [Finset.sum_range_succ']
    apply (norm_add_le _ _).trans
    have hfirst : ‖row (H+1) p 1 u‖ ≤ (2:ℝ)^p := by
      apply (beta_row_scaled (by omega) hu).trans
      interval_cases p <;> norm_num [Finset.sum_range_succ,Nat.choose,Nat.ascFactorial]
    have hrest (M : ℕ) : (∑ j ∈ Finset.range M, (1/12:ℝ)^(j+2)) ≤ 1/132 := by
      induction M with
      | zero => norm_num
      | succ M ih =>
        rw [Finset.sum_range_succ']
        simp only [show ∀ j : ℕ, j+1+2=j+2+1 by omega, pow_succ (1/12:ℝ) (_+2),← Finset.sum_mul]
        linarith
    have hT : ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1+1)/(Nat.choose (H+1) (j+1+1):ℂ)*
        row (H+1) p (j+1+1) u‖ ≤ 4/132 := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ j ∈ Finset.range H, 4*(1/12:ℝ)^(j+2) := by
          apply Finset.sum_le_sum
          intro j hj
          have hij : j+1+1 ≤ H+1 := by simpa using hj
          rw [norm_mul]
          apply (mul_le_mul (hc _ hij) (hrow _ hij) (norm_nonneg _) (pow_nonneg hx _)).trans
          calc
            _ = 4*(x*2^p)^(j+2) := by rw [mul_pow]; ring
            _ ≤ _ := by gcongr
        _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [hrest H]
    have hhead := mul_le_mul (hc 1 (by omega)) hfirst (norm_nonneg _) (pow_nonneg hx 1)
    simp only [Nat.zero_add,norm_mul,pow_one] at *
    linarith only [hhead,hrest H,hT,hb]

private noncomputable def leadingRow (p : ℕ) (v : ℂ) :=
  ∑ j ∈ Finset.range (p+1), ((p.choose j*j.factorial:ℕ):ℂ)*v^j

private theorem leadingRow_lower {p : ℕ} (hp : p ≤ 3) {v : ℂ}
    (hv : ‖v‖ ≤ 2/5) : 23/100 ≤ ‖leadingRow p v‖ := by
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hv 3
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) hv 4
  have h₅ := pow_le_pow_left₀ (norm_nonneg _) hv 5
  interval_cases p
  · norm_num [leadingRow,Finset.sum_range_succ]
  · have h := norm_sub_le (1+v) v
    norm_num [leadingRow,Finset.sum_range_succ] at h ⊢
    linarith
  · let F := 1+2*v+2*v^2
    have he : 1 = (1-v)*F + (-v+2*v^3) := by dsimp [F]; ring
    have h := norm_add_le ((1-v)*F) (-v+2*v^3)
    rw [← he,norm_one,norm_mul] at h
    have h1 := norm_sub_le (1:ℂ) v
    have h2 := norm_add_le (-v) (2*v^3)
    simp only [norm_one,norm_mul,norm_pow,norm_neg,Complex.norm_ofNat] at h1 h2
    have hh := mul_le_mul_of_nonneg_right (show ‖1-v‖ ≤ 7/5 by linarith) (norm_nonneg F)
    norm_num [leadingRow,Finset.sum_range_succ,Nat.choose,Nat.factorial]
    change 23/100 ≤ ‖F‖
    linarith
  · let F := 1+3*v+6*v^2+6*v^3
    let G := 1-3*v+3*v^2
    have he : 1 = G*F + (3*v^3-18*v^5) := by dsimp [G,F]; ring
    have h := norm_add_le (G*F) (3*v^3-18*v^5)
    rw [← he,norm_one,norm_mul] at h
    have h1 := norm_sub_le (1:ℂ) (3*v)
    have h2 := norm_add_le (1-3*v) (3*v^2)
    have h3 := norm_sub_le (3*v^3) (18*v^5)
    simp only [norm_one,norm_mul,norm_pow,Complex.norm_ofNat] at h1 h2 h3
    have hm := mul_le_mul_of_nonneg_right (show ‖G‖ ≤ 67/25 by dsimp [G]; linarith) (norm_nonneg F)
    change 23/100 ≤ ‖leadingRow 3 v‖
    have heq : leadingRow 3 v = F := by norm_num [leadingRow,Finset.sum_range_succ,Nat.choose,Nat.factorial,F]
    rw [heq]
    linarith

private theorem beta_leading_error {H p : ℕ} (hH : 296 ≤ H) (hp : p ≤ 3)
    {u : ℂ} (hu : ‖u‖ ≤ (2/5)*((H:ℝ)+2)) :
    ‖row H p 0 u-leadingRow p (-u/((H:ℂ)+2))‖ ≤ 1/10 := by
  set s : ℝ := (H:ℝ)+2
  let v : ℂ := -u/(s:ℂ)
  have hs : 298 ≤ s := by dsimp [s]; exact_mod_cast (show 298 ≤ H+2 by omega)
  have hsp : 0 < s := by linarith
  have hv : ‖v‖ ≤ 2/5 := by
    rw [show v=_ from rfl,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsp,div_le_iff₀ hsp]
    exact hu
  have he : (s:ℂ) = (H:ℂ)+2 := by dsimp [s]; push_cast; rfl
  rw [← he]
  change ‖row H p 0 u-leadingRow p v‖ ≤ _
  dsimp only [row,leadingRow]
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (p+1), ((p.choose j*j.factorial:ℕ):ℝ)*(2/5)^j*(1/40) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjp : j ≤ p := by simpa using hj
      have hj3 := hjp.trans hp
      let D := ((H+2).ascFactorial j:ℝ)
      have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.ascFactorial_pos H.succ j
      have hlow : s^j ≤ D := by dsimp [s,D]; exact_mod_cast Nat.pow_succ_le_ascFactorial (H+2) j
      have hhigh : D ≤ (41/40:ℝ)*s^j := by
        have hA : D ≤ (s+2)^j := by
          dsimp [D,s]
          exact_mod_cast (Nat.ascFactorial_le_pow_add (H+1) j).trans
            (Nat.pow_le_pow_left (by omega : H+1+j ≤ H+2+2) j)
        have hB := pow_le_pow_left₀ (show 0 ≤ s+2 by linarith)
          (show s+2 ≤ (1007/1000)*s by linarith) j
        rw [mul_pow] at hB
        apply (hA.trans hB).trans
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hsp.le _)
        interval_cases j <;> norm_num
      have hratio : |s^j/D-1| ≤ 1/40 := by
        rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hD).mpr hlow))]
        have hh : 39/40 ≤ s^j/D := (le_div_iff₀ hD).mpr (by linarith [pow_nonneg hsp.le j])
        linarith
      have hDj : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
      have hsj : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsp.ne'
      rw [betaRadialCoeff_rising _ _ _ _ (Nat.zero_le _)]
      have hi : ((↑((p.choose j : ℚ)*((0+1).ascFactorial j:ℚ)/((H+2).ascFactorial j:ℚ)):ℂ)*(-u)^j
        - ((p.choose j*j.factorial:ℕ):ℂ)*v^j) =
        ((p.choose j*j.factorial:ℕ):ℂ)*v^j*((s^j/D-1:ℝ):ℂ) := by
        simp only [Nat.zero_add,Nat.one_ascFactorial]
        push_cast
        dsimp only [v,D] at *
        push_cast at *
        rw [div_pow]
        field_simp [hsj,hDj]
      rw [hi,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      gcongr
    _ ≤ _ := by
      interval_cases p <;> norm_num [Finset.sum_range_succ,Nat.choose,Nat.factorial]

/-- In the macroscopic region there are at most three large reciprocals.
Their single collapsed variable has a cubic beta row with uniform clearance. -/
theorem EndpointViolation.radius_lt_quarter_add {n : ℕ} (hn : 300 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    a < (n:ℝ)/4+25 := by
  classical
  by_contra! ha
  have hnR : (300:ℝ) ≤ n := by exact_mod_cast hn
  have ha0 := V.radius_pos
  have haU := (V.radius_lt_three_sevenths (by omega)).2
  let C := (rootPoly z).derivative.roots
  let q (ξ : ℂ) := ((a:ℂ)-ξ)⁻¹
  let small := C.filter fun ξ => ‖q ξ‖ ≤ 1/25
  let large := C.filter fun ξ => ¬ ‖q ξ‖ ≤ 1/25
  let H := small.card
  let p := large.card
  have hsplit : small+large=C := Multiset.filter_add_not _ _
  obtain ⟨v,hv⟩ := BorceaVariance.multiset_fin_enumeration small
  obtain ⟨w,hw⟩ := BorceaVariance.multiset_fin_enumeration large
  have hvj (j : Fin H) : v j ∈ small := by rw [← hv]; simp
  have hwj (j : Fin p) : w j ∈ large := by rw [← hw]; simp
  have hcard : H+p+1=n := by
    have hc : C.card = n-1 := by
      dsimp [C]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]; simp [rootPoly]
    have hs := congrArg Multiset.card hsplit
    rw [Multiset.card_add,hc] at hs
    change small.card+large.card+1=n
    omega
  have hsum := critical_convex_average (by omega : 2 ≤ n) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [V.total,div_self (by linarith),div_le_one (by linarith)] at hsum
  change (C.map norm).sum ≤ (n:ℝ)-1 at hsum
  rw [← hsplit,Multiset.map_add,Multiset.sum_add] at hsum
  conv at hsum => lhs; rw [← hv,← hw]
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at hsum
  have hsc (j : Fin H) : ‖q (v j)‖ ≤ 1/25 := (Multiset.mem_filter.mp (hvj j)).2
  have hlc (j : Fin p) : 1/25 < ‖q (w j)‖ := lt_of_not_ge (Multiset.mem_filter.mp (hwj j)).2
  have far (ξ : ℂ) (hξ : ξ ∈ C) : 1 ≤ ‖(a:ℂ)-ξ‖ := by
    simpa only [V.mark_eq,dist_eq_norm] using (V.outside ξ (Polynomial.isRoot_of_mem_roots hξ)).le
  have hwl (j : Fin p) : a-25 ≤ ‖w j‖ := by
    have h := hlc j
    rw [show q (w j)=_ from rfl,norm_inv,← one_div,lt_div_iff₀ (by
      linarith [far _ (Multiset.mem_filter.mp (hwj j)).1])] at h
    have ht := norm_sub_norm_le (a:ℂ) (w j)
    rw [Complex.norm_real,Real.norm_of_nonneg ha0.le] at ht
    linarith
  have hrest := Finset.sum_nonneg (s:=Finset.univ) (fun (j:Fin H) _ => norm_nonneg (v j))
  have hpc := Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin p) _ => hwl j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hpc
  have hp : p ≤ 3 := by
    by_contra! h
    have h4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    linarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ a-25 by linarith)]
  have hH : 296 ≤ H := by omega
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hcard
  have hpR : (p:ℝ) ≤ 3 := by exact_mod_cast hp
  have ub : a ≤ (2/5)*((H:ℝ)+2) := by
    by_contra! e
    have hh : (2/5)*((n:ℝ)-2) ≤ a := by linarith
    have hc : 240*((n:ℝ)-2*a+2) ≤ n*(3*a-n-3) := by
      nlinarith only [hh,hnR,sq_nonneg ((n:ℝ)-300),
        mul_nonneg ((show (0:ℝ) ≤ n by positivity)) (sub_nonneg.mpr hh)]
    obtain ⟨w,hw,hc⟩ := critical_in_disk_pair_threshold (by omega) z i V.mark_eq hc V.total
    exact (V.outside w hw).not_ge hc
  let b (j : Fin H) := 1-(a:ℂ)*q (v j)
  let y (j : Fin p) := (a:ℂ)*q (w j)
  have hb (j : Fin H) : ‖b j‖ ≤ ‖v j‖/25 := by
    have hne : (a:ℂ)-v j ≠ 0 := norm_pos_iff.mp (by
      linarith [far _ (Multiset.mem_filter.mp (hvj j)).1])
    have he : b j = -v j*q (v j) := by dsimp [b,q]; field_simp; ring
    rw [he,norm_mul,norm_neg,div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (hsc j) (norm_nonneg _)
  have hbudget : ((∑ j, ‖b j‖)/(H:ℝ))*2^p ≤ 1/12 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hb j)
    rw [← Finset.sum_div] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast (show 0 < H by omega))]
    have hmult := mul_le_mul_of_nonneg_left (show (n:ℝ)/4 ≤ a-25 by linarith) (Nat.cast_nonneg (α:=ℝ) p)
    rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 by omega) with e|e|e|e <;>
      simp only [e] at hcR hpc hmult ⊢ <;> norm_num at hcR hpc hmult ⊢ <;> linarith
  have hy (j : Fin p) : ‖y j‖ ≤ a := by
    have hq : ‖q (w j)‖ ≤ 1 := by
      simpa [q] using inv_le_one_of_one_le₀ (far _ (Multiset.mem_filter.mp (hwj j)).1)
    simpa [y,norm_mul,abs_of_pos ha0] using mul_le_of_le_one_right ha0.le hq
  obtain ⟨u,hu,hcollapse⟩ := finite_beta_collapse b y ha0.le hy
  let G (t : ℝ) := (C.map (fun ξ => 1+q ξ*((-(a:ℂ))*t))).prod
  have hG (t : ℝ) : G t = (∏ j, (1-(t:ℂ)+(t:ℂ)*b j))*(∏ j, (1-(t:ℂ)*y j)) := by
    dsimp only [G]
    rw [← hsplit,Multiset.map_add,Multiset.prod_add]
    conv_lhs => rw [← hv,← hw]
    simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro j _ <;> dsimp [b,y] <;> ring
  have hupp := exterior_primitive_bound (by omega : 2 ≤ n) z i 0 (by simpa [V.mark_eq] using ha0.ne')
    (by simpa using V.total) (fun ξ hξ => (V.outside ξ hξ).le)
  rw [V.mark_eq] at hupp
  simp only [zero_sub,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ha0.le] at hupp
  change (n:ℝ)*‖∫ t : ℝ in 0..1, G t‖ ≤ Real.exp (1-a) at hupp
  simp_rw [← hG] at hcollapse
  have ht : Real.exp (1-a) ≤ 1/100 := by
    rw [show 1-a = -(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (a-1)])
  have hnorm : ‖(H:ℂ)+1‖ = (H:ℝ)+1 := by simpa using Complex.norm_natCast (H+1)
  have hab := congrArg norm hcollapse
  rw [norm_mul,hnorm] at hab
  change ((H:ℝ)+1) * _ = ‖∑ l ∈ Finset.range (H+1),
    betaSymmetric b l/(H.choose l:ℂ) * row H p l u‖ at hab
  rw [Finset.sum_range_succ',show betaSymmetric b 0/(H.choose 0:ℂ)=1 by simp [betaSymmetric],one_mul] at hab
  have haI := mul_le_mul_of_nonneg_right (show (H:ℝ)+1 ≤ n by
    linarith [Nat.cast_nonneg (α:=ℝ) p]) (norm_nonneg (∫ t : ℝ in 0..1, G t))
  have hrow := beta_tail_bound hp b (hu.trans ub) hbudget
  let d := -u/((H:ℂ)+2)
  have hd : ‖d‖ ≤ 2/5 := by
    rw [show d=_ from rfl,norm_div,norm_neg,show ‖(H:ℂ)+2‖=(H:ℝ)+2 by simpa using Complex.norm_natCast (H+2),
      div_le_iff₀ (by positivity)]
    exact hu.trans ub
  have herr := beta_leading_error hH hp (hu.trans ub)
  have hbot := leadingRow_lower hp hd
  let T := ∑ l ∈ Finset.range H, betaSymmetric b (l+1)/(H.choose (l+1):ℂ)*row H p (l+1) u
  have ht1 := norm_sub_le (T+row H p 0 u) T
  rw [add_sub_cancel_left] at ht1
  have ht2 := norm_sub_le (row H p 0 u) (row H p 0 u-leadingRow p d)
  rw [sub_sub_cancel] at ht2
  change _ = ‖T+row H p 0 u‖ at hab
  change ‖T‖ ≤ _ at hrow
  change ‖row H p 0 u-leadingRow p d‖ ≤ _ at herr
  linarith

end Borcea
