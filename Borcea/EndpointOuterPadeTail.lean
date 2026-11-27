import Borcea.EndpointOuterShapeBoundary

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory

/-- A support-plane cover for the quarter preceding the terminal half of the segment. -/
private def Covered (A B l h : ℚ) : Prop :=
  ∀ a t : ℝ, (A:ℝ)≤a → a≤B → (l:ℝ)≤t → t≤h →
    ∃ (G : ℕ) (B' l' h' b β : ℚ), 0<G ∧ Accepted G B' l' h' b β ∧
      a≤B' ∧ (0:ℝ)≤l' ∧ (l':ℝ)≤t ∧ t≤h' ∧ (h':ℝ)≤1 ∧
      (b:ℝ)+(β:ℝ)/a≤ -(1/22) ∧ (β:ℝ)/a≤1/2

private theorem ofPlane {A B l h b β : ℚ} {G : ℕ}
    (hc : 0<G ∧ 0<A ∧ 0≤l ∧ h≤1 ∧ Accepted G B l h b β ∧
      b+β/A≤ -(1/22) ∧ β/A≤1/2) : Covered A B l h := by
  rintro a t ha hA hl hh
  obtain ⟨g,positive,lower,upper,check,rate,slope⟩ := hc
  have H := div_le_div_of_nonneg_left (Rat.cast_nonneg (K:=ℝ) |>.mpr check.2.1)
    (Rat.cast_pos (K:=ℝ) |>.mpr positive) ha
  refine ⟨G,B,l,h,b,β,g,check,hA,by exact_mod_cast lower,hl,hh,by exact_mod_cast upper,?_,?_⟩
  · have r := Rat.cast_le (K:=ℝ) |>.mpr rate
    push_cast at r
    linarith only [H,r]
  · have r := Rat.cast_le (K:=ℝ) |>.mpr slope
    push_cast at r
    exact H.trans r

private theorem splitRadius {A M B l h : ℚ}
    (left : Covered A M l h) (right : Covered M B l h) : Covered A B l h := by
  intro a t ha hA hl hh
  rcases le_total a (M:ℝ) with h | h
  · exact left a t ha h hl hh
  · exact right a t h hA hl hh

private theorem splitTime {A B l m h : ℚ}
    (left : Covered A B l m) (right : Covered A B m h) : Covered A B l h := by
  intro a t ha hA hl hh
  rcases le_total t (m:ℝ) with h | h
  · exact left a t ha hA hl h
  · exact right a t ha hA h hh

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem row0 : Covered (7/2) (61/16) (1/4) (9/32) :=
  ofPlane (G:=256) (b:=(-113/400)) (β:=(409/500)) (by decide +kernel)

private theorem row1 : Covered (61/16) (33/8) (1/4) (9/32) :=
  ofPlane (G:=64) (b:=(-2749/10000)) (β:=(873/1000)) (by decide +kernel)

private theorem row2 : Covered (7/2) (33/8) (9/32) (5/16) :=
  ofPlane (G:=128) (b:=(-3209/10000)) (β:=(119/125)) (by decide +kernel)

private theorem row3 : Covered (33/8) (19/4) (1/4) (9/32) :=
  ofPlane (G:=128) (b:=(-2797/10000)) (β:=(24/25)) (by decide +kernel)

private theorem row4 : Covered (33/8) (19/4) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-197/625)) (β:=(527/500)) (by decide +kernel)

private theorem row5 : Covered (7/2) (33/8) (5/16) (3/8) :=
  ofPlane (G:=64) (b:=(-3569/10000)) (β:=(217/200)) (by decide +kernel)

private theorem row6 : Covered (33/8) (19/4) (5/16) (3/8) :=
  ofPlane (G:=32) (b:=(-689/2000)) (β:=(152/125)) (by decide +kernel)

private theorem row7 : Covered (19/4) (43/8) (1/4) (5/16) :=
  ofPlane (G:=128) (b:=(-7/25)) (β:=(1107/1000)) (by decide +kernel)

private theorem row8 : Covered (43/8) 6 (1/4) (5/16) :=
  ofPlane (G:=64) (b:=(-11/40)) (β:=(1199/1000)) (by decide +kernel)

private theorem row9 : Covered (19/4) 6 (5/16) (3/8) :=
  ofPlane (G:=32) (b:=(-689/2000)) (β:=(141/100)) (by decide +kernel)

private theorem row10 : Covered (7/2) (19/4) (3/8) (1/2) :=
  ofPlane (G:=256) (b:=(-573/1250)) (β:=(359/250)) (by decide +kernel)

private theorem row11 : Covered (19/4) 6 (3/8) (1/2) :=
  ofPlane (G:=32) (b:=(-4291/10000)) (β:=(1713/1000)) (by decide +kernel)

private theorem quarterCover : Covered (7/2) 6 (1/4) (1/2) :=
  (splitTime (splitRadius (splitTime (splitRadius (splitTime (splitRadius row0 row1) row2) (splitTime row3 row4)) (splitRadius row5 row6)) (splitTime (splitRadius row7 row8) row9)) (splitRadius row10 row11))

/-- From degree 300, both products have exponential decay from time one quarter
to one, throughout the marked-radius interval from nine quarters to six. -/
theorem terminal_pade_outer {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/2≤a) (hA : a≤6) {t : ℝ} (ht : 1/4≤t) (hh : t≤1) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a t‖≤Real.exp (-(m:ℝ)/22) ∧
    directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp (-(m:ℝ)/24) := by
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  rcases le_total t (1/2) with hu | hl
  · obtain ⟨G,B,l,h,b,β,hG,ok,haB,hl0,hlt,hth,hh1,rate,slope⟩ :=
      quarterCover a t (by norm_num; exact ha) (by exact_mod_cast hA)
        (by norm_num; exact ht) (by norm_num; exact hu)
    have estimates := physical_plane (by omega : 0<m) hG v ζ hζ ok haB hl0 hlt hth hh1
    refine ⟨estimates.1.trans (Real.exp_le_exp.mpr ?_),estimates.2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
    · nlinarith only [mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (α:=ℝ) m)]
    · nlinarith only [mul_le_mul_of_nonneg_left rate (show 0≤(m:ℝ)-1 by linarith only [hmR]),hmR,slope]
  · have H := terminal_half_from300 hm v ζ hζ (by linarith only [ha]) hA hl hh
    refine ⟨H.1.trans (Real.exp_le_exp.mpr (by linarith only [hmR])),H.2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmR]))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩


theorem late_budget_sharp {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/2≤a) (hA : a≤6)
    (p : ℕ) {cap : ℝ} (hcap : a^(p+1)*secondMoment (reciprocalFamily a ζ)≤cap) :
    a^(p+1)*(∫t in (1/4:ℝ)..1,t^p*directMajorant (reciprocalFamily a ζ) a t)≤
      cap*(3/1000)*(((1/2:ℝ)^(p+1)-(1/4:ℝ)^(p+1))/(p+1)+
        (1-(1/2:ℝ)^(p+1))/(p+1)/1000) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let F (t:ℝ) := a^(p+1)*(t^p*directMajorant q a t)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hR : (299:ℝ)≤m := by exact_mod_cast hm
  have cap0 : 0≤cap := (mul_nonneg (pow_nonneg hp.le _) (QuadraticTangZhang.secondMoment_nonneg _)).trans hcap
  have S : ∑j,‖q j‖^2=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 _
  have hd₀ : (m:ℝ)*Real.exp (-(m:ℝ)/32)≤7/250 := by
    apply degree_decay (M:=299) (by decide) hm
    have H := exp_lower_quadratic_after_nat (x:=(299/32:ℝ)) 9 (by norm_num)
    norm_num at H ⊢
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [H]
  have hd : (m:ℝ)*Real.exp (-(m:ℝ)/24)≤3/1000 := by
    have z : Real.exp (-(m:ℝ)/96)≤1/10 := by
      rw [show -(m:ℝ)/96= -((m:ℝ)/96) by ring,Real.exp_neg,←one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have H := exp_lower_quadratic_after_nat (x:=(3:ℝ)) 3 (by norm_num)
      norm_num at H
      exact (show (10:ℝ)≤Real.exp 3 by linarith only [H]).trans (Real.exp_le_exp.mpr (by linarith only [hR]))
    have y := mul_le_mul hd₀ z (Real.exp_nonneg _) (by norm_num)
    rw [mul_assoc,←Real.exp_add,show -(m:ℝ)/32+ -(m:ℝ)/96= -(m:ℝ)/24 by ring] at y
    linarith only [y]
  have de2 : (m:ℝ)*Real.exp (-(m:ℝ)/16)≤(3/1000)/1000 := by
    have y := degree_decay (M:=598) (m:=2*m) (by decide) (by omega) (E:=6/1000000) (by
      have H := exp_lower_quadratic_after_nat (x:=(598/32:ℝ)) 18 (by norm_num)
      norm_num at H ⊢
      rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [H])
    push_cast at y
    rw [show -(2*(m:ℝ))/32= -(m:ℝ)/16 by ring] at y
    linarith only [y]
  have bound (t d b : ℝ) (tt : 0≤t) (dec : (m:ℝ)*Real.exp d≤b)
      (H : directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp d) : F t≤t^p*(cap*b) := by
    rw [S] at H
    have H1 := mul_le_mul_of_nonneg_left H (mul_nonneg (pow_nonneg hp.le (p+1)) (pow_nonneg tt p))
    have H2 := mul_le_mul hcap dec (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) cap0
    change a^(p+1)*s≤cap at hcap
    dsimp only [F]
    change a^(p+1)*s*((m:ℝ)*Real.exp d)≤_ at H2
    nlinarith only [H1,mul_le_mul_of_nonneg_left H2 (pow_nonneg tt p)]
  have cont : Continuous F := by dsimp only [F];unfold directMajorant;fun_prop
  have mI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/4:ℝ)≤1/2)
    (cont.intervalIntegrable _ _) (((continuous_id.pow p).mul_const (cap*(3/1000))).intervalIntegrable _ _)
    (fun t ht=>bound t _ (3/1000) (by linarith only [ht.1]) hd
      (terminal_pade_outer hm v ζ hζ ha hA ht.1 (by linarith only [ht.2])).2)
  have lI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/2:ℝ)≤1)
    (cont.intervalIntegrable _ _) (((continuous_id.pow p).mul_const (cap*((3/1000)/1000))).intervalIntegrable _ _)
    (fun t ht=>bound t _ _ (by linarith only [ht.1]) de2
      (terminal_half_from300 hm v ζ hζ (by linarith only [ha]) hA ht.1 ht.2).2)
  simp only [Pi.pow_apply,id_eq,intervalIntegral.integral_mul_const,integral_pow,one_pow] at mI lI
  rw [←intervalIntegral.integral_const_mul]
  change (∫t in (1/4:ℝ)..1,F t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ:=volume) (1/4) (1/2))
    (cont.intervalIntegrable _ 1)]
  apply (add_le_add mI lI).trans_eq
  ring


end Borcea.EndpointShape
