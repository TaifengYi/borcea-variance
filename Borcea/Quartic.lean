import Borcea.LargeDegree
import Borcea.Monotonicity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Borcea

private lemma antipodal_cost (o a c : ℂ) :
    2 * ‖a‖ ≤ dist (o+a) c + dist (o-a) c := by
  have ht := dist_triangle (o+a) c (o-a)
  rw [dist_comm c (o-a)] at ht
  have he : dist (o+a) (o-a) = 2*‖a‖ := by
    rw [dist_eq_norm, show o+a-(o-a)=2*a by ring, norm_mul]
    norm_num
  rwa [he] at ht

private lemma antipodal_critical (a b : ℂ) : ∃ v : ℂ,
    (v=0 ∨ 2*v^2=a^2+b^2) ∧ ‖a-v‖ ≤ (‖a‖+‖b‖)/2 := by
  by_cases hsmall : ‖a‖ ≤ ‖b‖
  · exact ⟨0, Or.inl rfl, by rw [sub_zero]; linarith⟩
  have hpos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) (lt_of_not_ge hsmall)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((a^2+b^2)/2) (by decide : 0<2)
  have hvsq : 2*v^2=a^2+b^2 := by linear_combination 2*hv
  have pick (v : ℂ) (hv : 2*v^2=a^2+b^2) (hfar : ‖a‖ ≤ ‖a+v‖) :
      ‖a-v‖ ≤ (‖a‖+‖b‖)/2 := by
    have hx : (a-v)*(a+v)=(a^2-b^2)/2 := by linear_combination -hv/2
    have hh := congrArg norm hx
    rw [norm_mul, norm_div] at hh
    norm_num at hh
    have ht := norm_sub_le (a^2) (b^2)
    simp only [norm_pow] at ht
    have hm := mul_le_mul_of_nonneg_left hfar (norm_nonneg (a-v))
    have hprod := mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) (norm_nonneg b)
    by_contra! bad
    nlinarith only [hh, ht, hm, hprod, mul_pos hpos (sub_pos.mpr bad)]
  by_cases hfar : ‖a‖ ≤ ‖a+v‖
  · exact ⟨v, Or.inr hvsq, pick v hvsq hfar⟩
  · have ht := antipodal_cost v a 0
    simp only [dist_zero_right] at ht
    rw [add_comm v a, norm_sub_rev v a] at ht
    have hf : ‖a‖ ≤ ‖a+(-v)‖ := by rw [← sub_eq_add_neg]; linarith
    have he : 2*(-v)^2=a^2+b^2 := by simpa using hvsq
    exact ⟨-v, Or.inr he, pick (-v) he hf⟩

/-- The endpoint holds at all four marks of a parallelogram with arbitrary
complex diagonals, including coincident vertices. -/
theorem parallelogram_quartic {p : ℝ} (hp : 1 ≤ p) (o a b : ℂ) (i : Fin 4) :
    MarkedBound p ![o+a,o-a,o+b,o-b] i := by
  apply MarkedBound.mono (p := 1) _ zero_lt_one hp
  intro c
  let z : Fin 4 → ℂ := ![o+a,o-a,o+b,o-b]
  have ev (v : ℂ) : (rootPoly z).derivative.eval (o+v) = 2*v*(2*v^2-a^2-b^2) := by
    simp [rootPoly, z, Fin.prod_univ_succ, Polynomial.derivative_mul]
    ring
  have cost : (‖a‖+‖b‖)/2 ≤ (∑ j, dist (z j) c)/4 := by
    have ha := antipodal_cost o a c
    have hb := antipodal_cost o b c
    simp at ha hb
    simp [z,Fin.sum_univ_succ]
    linarith
  have witness (u v : ℂ) (he : v=0 ∨ 2*v^2=a^2+b^2)
      (hd : ‖u-v‖ ≤ (‖a‖+‖b‖)/2) :
      ∃ w, (rootPoly z).derivative.eval w=0 ∧ dist (o+u) w ≤ (∑ j, dist (z j) c)/4 := by
    refine ⟨o+v, ?_, ?_⟩
    · rw [ev]; rcases he with rfl | hh
      · ring
      · rw [hh]; ring
    · simpa [dist_eq_norm] using hd.trans cost
  obtain ⟨v,hv,hd⟩ := antipodal_critical a b
  obtain ⟨w,hw,hw'⟩ := antipodal_critical b a
  rw [add_comm (b^2) (a^2)] at hw
  rw [add_comm ‖b‖ ‖a‖] at hw'
  have neg (u : ℂ) (h : u=0 ∨ 2*u^2=a^2+b^2) : -u=0 ∨ 2*(-u)^2=a^2+b^2 := by
    simpa using h
  simp only [Real.rpow_one]
  fin_cases i
  · exact witness a v hv hd
  · simpa [z,sub_eq_add_neg] using witness (-a) (-v) (neg v hv) (by rwa [neg_sub_neg, norm_sub_rev])
  · exact witness b w hw hw'
  · simpa [z,sub_eq_add_neg] using witness (-b) (-w) (neg w hw) (by rwa [neg_sub_neg, norm_sub_rev])

private def edgeDerivative (x y z t : ℝ) : ℝ :=
  -(x-t)*(y-t)*(z-t) + t*((x-t)*(y-t)+(y-t)*(z-t)+(z-t)*(x-t))

private lemma edge_zero {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ (x+y+z)/12 ∧ edgeDerivative x y z w = 0 := by
  let s := min x ((x+y+z)/12)
  have h0 : 0 ≤ s := le_min hx (by linarith)
  have hs : 0 ≤ edgeDerivative x y z s := by
    by_cases hx' : x ≤ (x+y+z)/12
    · simp [s, min_eq_left hx', edgeDerivative]
      exact mul_nonneg hx (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (hxy.trans hyz)))
    · have hsum : 12*s=x+y+z := by dsimp [s]; rw [min_eq_right (le_of_not_ge hx')]; ring
      have hX : 0 ≤ x-s := sub_nonneg.mpr (min_le_left ..)
      have hY : 0 ≤ y-s := by linarith
      have hZ : 0 ≤ z-s := by linarith
      have id : 9*edgeDerivative x y z s =
          (x-s)*(y-z)^2 + (y-s)*(z-x)^2 + (z-s)*(x-y)^2 := by
        unfold edgeDerivative
        linear_combination ((x-s)*(y-s)+(y-s)*(z-s)+(z-s)*(x-s))*hsum
      nlinarith only [id, mul_nonneg hX (sq_nonneg (y-z)),
        mul_nonneg hY (sq_nonneg (z-x)), mul_nonneg hZ (sq_nonneg (x-y))]
  have hzero : edgeDerivative x y z 0 ≤ 0 := by
    simp [edgeDerivative]
    nlinarith only [mul_nonneg (mul_nonneg hx (hx.trans hxy)) ((hx.trans hxy).trans hyz)]
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc h0 (f := edgeDerivative x y z)
    (by unfold edgeDerivative; fun_prop) (show 0 ∈ Set.Icc _ _ from ⟨hzero,hs⟩)
  exact ⟨w, hw.1, hw.2.trans (min_le_right ..), he⟩

private lemma sum_four (f : Fin 4 → ℝ) : (∑ i, f i) = f 0+f 1+f 2+f 3 := by
  simp [Fin.sum_univ_succ]
  ring

private lemma affine_dist (o k : ℂ) (x y : ℝ) :
    dist (o+k*x) (o+k*y) = ‖k‖*|x-y| := by
  rw [dist_eq_norm, show o+k*(x:ℂ)-(o+k*(y:ℂ))=k*((x-y:ℝ):ℂ) by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]

private lemma quartic_left (o k : ℂ) {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    MarkedBound 1 ![o,o+k*x,o+k*y,o+k*z] 0 := by
  intro c
  obtain ⟨w,h0,hw,he⟩ := edge_zero hx hxy hyz
  refine ⟨o+k*w, ?_, ?_⟩
  · have hc := congrArg Complex.ofReal he
    change (edgeDerivative x y z w : ℂ)=0 at hc
    unfold edgeDerivative at hc
    push_cast at hc
    simp [rootPoly, Fin.prod_univ_succ, Polynomial.derivative_mul]
    linear_combination k^3*hc
  · have d (r : ℝ) (hr : 0 ≤ r) : dist o (o+k*r) = ‖k‖*r := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero, zero_sub, abs_neg, abs_of_nonneg hr]
        using affine_dist o k 0 r
    have tr (r : ℝ) (hr : 0 ≤ r) : ‖k‖*r ≤ dist o c + dist (o+k*r) c := by
      rw [← d r hr, dist_comm (o+k*r) c]
      exact dist_triangle .. 
    simp only [Real.rpow_one, sum_four]
    change dist o (o+k*w) ≤ (dist o c+dist (o+k*x) c+dist (o+k*y) c+dist (o+k*z) c)/4
    rw [d w h0]
    linarith [mul_le_mul_of_nonneg_left hw (norm_nonneg k), tr x hx, tr y (hx.trans hxy),
      tr z ((hx.trans hxy).trans hyz), dist_nonneg (x := o+k*x) (y := c),
      dist_nonneg (x := o+k*y) (y := c), dist_nonneg (x := o+k*z) (y := c)]

/-- A marked quartic root that minimizes the total distance to the roots satisfies the
endpoint. This applies to either middle root of a collinear quartic. -/
theorem quartic_median_mark {p : ℝ} (hp : 1 ≤ p) (z : Fin 4 → ℂ) (i : Fin 4)
    (hm : ∀ c, (∑ j, dist (z i) (z j)) ≤ ∑ j, dist (z j) c) : MarkedBound p z i := by
  apply MarkedBound.mono (p := 1) _ zero_lt_one hp
  intro c
  simp only [Real.rpow_one]
  set S := ∑ j, dist (z j) c
  have hs : 0 ≤ S := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  apply critical_in_disk_of_product (by decide) z i (by positivity)
  have hcard : (Finset.univ.erase i).card = 3 := by simp
  have hprod := prod_le_mean_pow (Finset.univ.erase i) (fun j => dist (z i) (z j))
    (by omega) (fun _ _ => dist_nonneg)
  rw [hcard] at hprod
  have hsum := Finset.sum_erase_add Finset.univ (fun j => dist (z i) (z j)) (Finset.mem_univ i)
  simp only [dist_self, add_zero] at hsum
  rw [hsum] at hprod
  apply hprod.trans
  have hpow := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => dist_nonneg)) (hm c) 3
  change (∑ j, dist (z i) (z j))^3 ≤ S^3 at hpow
  norm_num
  nlinarith only [hpow, pow_nonneg hs 3]

private lemma reindex_mark {n : ℕ} (z : Fin n → ℂ) (e : Equiv.Perm (Fin n))
    (i : Fin n) (p : ℝ) : MarkedBound p (z ∘ e) i ↔ MarkedBound p z (e i) := by
  have hpoly : rootPoly (z ∘ e) = rootPoly z :=
    Equiv.prod_comp e (fun j => Polynomial.X-Polynomial.C (z j))
  have hsum (c : ℂ) : (∑ j, dist (z (e j)) c ^ p) = ∑ j, dist (z j) c ^ p :=
    Equiv.sum_comp e (fun j => dist (z j) c ^ p)
  unfold MarkedBound
  simp only [hpoly, Function.comp_apply, hsum]

private lemma sorted_left (o k : ℂ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    MarkedBound 1 ![o+k*a,o+k*b,o+k*c,o+k*d] 0 := by
  have h := quartic_left (o+k*a) k (x := b-a) (y := c-a) (z := d-a) (by linarith)
    (by linarith) (by linarith)
  have eqv (r : ℝ) : o+k*a+k*(r-a:ℝ) = o+k*r := by push_cast; ring
  simpa only [eqv] using h

private lemma sorted_quartic (o k : ℂ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (i : Fin 4) : MarkedBound 1 ![o+k*a,o+k*b,o+k*c,o+k*d] i := by
  let f := fun r : ℝ => o+k*r
  let z : Fin 4 → ℂ := ![f a,f b,f c,f d]
  have middle (j : Fin 4) (r : ℝ) (hrb : b ≤ r) (hrc : r ≤ c) (hj : z j=f r) :
      MarkedBound 1 z j := by
    apply quartic_median_mark le_rfl
    intro t
    have pair (u v : ℝ) (hu : u ≤ v) : ‖k‖*(v-u) ≤ dist (f u) t + dist (f v) t := by
      have ht := dist_triangle (f v) t (f u)
      rw [dist_comm t (f u), add_comm, affine_dist, abs_of_nonneg (sub_nonneg.mpr hu)] at ht
      exact ht
    rw [sum_four,sum_four,hj]
    change dist (f r) (f a)+dist (f r) (f b)+dist (f r) (f c)+dist (f r) (f d) ≤
      dist (f a) t + dist (f b) t + dist (f c) t + dist (f d) t
    simp only [f, affine_dist, abs_of_nonneg (sub_nonneg.mpr (hab.trans hrb)),
      abs_of_nonneg (sub_nonneg.mpr hrb), abs_of_nonpos (sub_nonpos.mpr hrc),
      abs_of_nonpos (sub_nonpos.mpr (hrc.trans hcd))]
    linarith only [pair a d ((hab.trans hbc).trans hcd), pair b c hbc]
  fin_cases i
  · exact sorted_left o k hab hbc hcd
  · exact middle 1 b le_rfl hbc rfl
  · exact middle 2 c hbc le_rfl rfl
  · have rev : z ∘ Fin.revPerm = ![f d,f c,f b,f a] := by funext j; fin_cases j <;> rfl
    have h := sorted_left o (-k) (neg_le_neg hcd) (neg_le_neg hbc) (neg_le_neg hab)
    have h' : MarkedBound 1 (z ∘ Fin.revPerm) 0 := by rw [rev]; simpa [f] using h
    change MarkedBound 1 z (Fin.revPerm (0 : Fin 4))
    exact (reindex_mark z Fin.revPerm 0 1).mp h'

/-- All marks of every collinear quartic satisfy the endpoint. The real coordinates
may repeat and may be supplied in any order. -/
theorem collinear_quartic {p : ℝ} (hp : 1 ≤ p) (o k : ℂ) (x : Fin 4 → ℝ) (i : Fin 4) :
    MarkedBound p (fun j => o+k*(x j)) i := by
  apply MarkedBound.mono (p := 1) _ zero_lt_one hp
  let e := Tuple.sort x
  let f : Fin 4 → ℂ := fun j => o+k*(x j)
  have hm := Tuple.monotone_sort x
  have eqv : f ∘ e = ![f (e 0), f (e 1), f (e 2), f (e 3)] := by
    funext j
    fin_cases j <;> rfl
  have h := sorted_quartic o k (hm (by decide : (0 : Fin 4) ≤ 1))
    (hm (by decide : (1 : Fin 4) ≤ 2)) (hm (by decide : (2 : Fin 4) ≤ 3)) (e.symm i)
  have h' : MarkedBound 1 (f ∘ e) (e.symm i) := by rw [eqv]; exact h
  simpa using (reindex_mark f e (e.symm i) 1).mp h'

end Borcea
