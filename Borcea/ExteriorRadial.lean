import Borcea.ExteriorBulk

/-! The small-u envelope in the radial-six argument, including the transition
through 1 at which a single critical factor may vanish. -/

namespace Borcea

private lemma radial_secant_slopes {a u : ℝ} (ha : 6 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 3/2) :
    let L := (Real.log (1+u) - Real.log (1-u/a))/(a+1)
    u/(a*(a-u)) ≤ L ∧ (1+u)^2*L ≤ (37/40)*u := by
  have hap : 0 < a := by linarith
  have hau : 0 < a-u := by linarith
  have hp : 0 < 1-u/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith))
  have hz := Real.log_nonpos hp.le (by linarith [div_nonneg hu hap.le])
  have hlo : (2/5)*u ≤ Real.log (1+u) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hu)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hu (show 0≤3/2-u by linarith)]
  have hlow : (a+1) ≤ (2/5)*(a*(a-u)) := by
    nlinarith [mul_nonneg hap.le (show 0≤a-u-9/2 by linarith)]
  have hinv : (1-u/a)⁻¹-1 = u/(a-u) := by field_simp; ring
  have hlog : -Real.log (1-u/a) ≤ (2/9)*u := by
    have h1 := Real.one_sub_inv_le_log_of_pos hp
    have h2 : u/(a-u) ≤ (2/9)*u := (div_le_iff₀ hau).mpr (by
      nlinarith [mul_nonneg hu (show 0≤a-u-9/2 by linarith)])
    linarith only [h1,h2,hinv]
  have hsq : (1+u)^2 ≤ 25/4 := by
    nlinarith [mul_nonneg (by linarith : 0≤3/2-u) (by linarith : 0≤7/2+u)]
  have hlog1 : (1+u)^2 * Real.log (1+u) ≤ 81/16*u := by
    by_cases hs : u ≤ 5/4
    · have hs' : (1+u)^2 ≤ 81/16 := by
        nlinarith [mul_nonneg (by linarith : 0≤5/4-u) (by linarith : 0≤13/4+u)]
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+u)
      nlinarith only [mul_le_mul_of_nonneg_right hs' hu,
        mul_le_mul_of_nonneg_left h (sq_nonneg (1+u))]
    · have hx : 0 ≤ 1+u := by linarith
      have hsqrt : 3/2 ≤ Real.sqrt (1+u) := by
        nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg (1+u)]
      have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1+u))
      rw [Real.log_sqrt hx] at he
      have h : Real.log (1+u) ≤ 4/5*u := by
        nlinarith only [he, Real.sq_sqrt hx, mul_nonneg
          (show 0 ≤ Real.sqrt (1+u)-1 by linarith) (sub_nonneg.mpr hsqrt)]
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (1+u)),
        mul_le_mul_of_nonneg_right hsq hu, hu]
  dsimp only
  constructor
  · rw [div_le_div_iff₀ (mul_pos hap hau) (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hlow hu,
      mul_le_mul_of_nonneg_right (show (2/5)*u ≤ Real.log (1+u) - Real.log (1-u/a) by linarith)
        (mul_nonneg hap.le hau.le)]
  · rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith only [hlog1, mul_le_mul_of_nonneg_left hlog (sq_nonneg (1+u)),
      mul_le_mul_of_nonneg_right hsq hu, mul_le_mul_of_nonneg_right ha hu, hu]

private lemma radial_identity (a u : ℝ) (ha : a ≠ 0) (w : ℂ) :
    ‖(a:ℂ)-w-(u:ℂ)‖^2 = (1-u/a)*‖(a:ℂ)-w‖^2 + (u/a)*(‖w‖^2-a*(a-u)) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_im, Complex.sub_re,
    Complex.ofReal_im, Complex.ofReal_re]
  field_simp
  ring

private lemma radial_factor {a u : ℝ} (ha : 6 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 3/2)
    (w : ℂ) (hd : 1 ≤ ‖(a:ℂ)-w‖) :
    let L := (Real.log (1+u)-Real.log (1-u/a))/(a+1)
    ‖1-(u:ℂ)/((a:ℂ)-w)‖ ≤ (1-u/a)*Real.exp (L*‖w‖) := by
  let d := ‖(a:ℂ)-w‖
  let v := ‖w‖
  let L := (Real.log (1+u)-Real.log (1-u/a))/(a+1)
  have hap : 0 < a := by linarith
  have hau : 0 < a-u := by linarith
  have hb : 0 < 1-u/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith))
  have h1u : 0 < 1+u := by linarith
  have hv : 0 ≤ v := norm_nonneg _
  have hd1 : 1 ≤ d := hd
  have hd0 : 0 < d := by linarith
  have hden : (a:ℂ)-w ≠ 0 := norm_pos_iff.mp hd0
  have hdu : d ≤ a+v := by simpa [d,v,abs_of_nonneg hap.le] using norm_sub_le (a:ℂ) w
  have hav : 0 < a+v := by linarith
  obtain ⟨hL,hLu⟩ := radial_secant_slopes ha hu hu'
  change u/(a*(a-u)) ≤ L at hL
  change (1+u)^2*L ≤ 37/40*u at hLu
  have hLpos : 0 ≤ L := (div_nonneg hu (mul_nonneg hap.le hau.le)).trans hL
  let b := ‖1-(u:ℂ)/((a:ℂ)-w)‖
  have hbp : 0 ≤ b := norm_nonneg _
  change b ≤ (1-u/a)*Real.exp (L*v)
  have he : b^2*d^2 = (1-u/a)*d^2 + (u/a)*(v^2-a*(a-u)) := by
    have e : 1-(u:ℂ)/((a:ℂ)-w) = ((a:ℂ)-w-u)/((a:ℂ)-w) := by field_simp
    dsimp [b,d,v]
    rw [e,norm_div,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hd0.ne')]
    exact radial_identity a u hap.ne' w
  have hbtop : b ≤ 1+u := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
    exact add_le_add_right (div_le_self hu hd) _
  have htop : (1-u/a)*Real.exp (L*(a+1)) = 1+u := by
    dsimp only [L]
    rw [div_mul_cancel₀ _ (by linarith), Real.exp_sub, Real.exp_log h1u, Real.exp_log hb]
    field_simp
  by_cases hsmall : v^2 ≤ a*(a-u)
  · have hcompare : b^2 ≤ (1-u/(a+v))^2 := by
      have hid : (1-u/(a+v))^2*(a+v)^2 =
          (1-u/a)*(a+v)^2 + (u/a)*(v^2-a*(a-u)) := by field_simp; ring
      have hs : b^2 ≤ 1-u/a := by
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd0)).mp
        nlinarith only [he, mul_nonpos_of_nonneg_of_nonpos (div_nonneg hu hap.le) (sub_nonpos.mpr hsmall)]
      have hdiff := mul_nonneg (sub_nonneg.mpr hs)
        (sub_nonneg.mpr (pow_le_pow_left₀ hd0.le hdu 2))
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hav)).mp
      nlinarith only [he, hid, hdiff]
    have hpos : 0 ≤ 1-u/(a+v) := sub_nonneg.mpr ((div_le_one hav).mpr (by linarith))
    have hval : b ≤ 1-u/(a+v) := by nlinarith
    have hdiv : 1-u/(a+v) = (1-u/a)*(1+u*v/((a+v)*(a-u))) := by field_simp; ring
    have hcoef : u/((a+v)*(a-u)) ≤ L := by
      apply le_trans _ hL
      exact div_le_div_of_nonneg_left hu (mul_pos hap hau)
        (mul_le_mul_of_nonneg_right (by linarith) hau.le)
    rw [hdiv] at hval
    apply hval.trans (mul_le_mul_of_nonneg_left _ hb.le)
    apply le_trans _ (Real.add_one_le_exp _)
    rw [mul_div_right_comm]
    linarith [mul_le_mul_of_nonneg_right hcoef hv]
  · by_cases hlarge : a+1 ≤ v
    · calc
        b ≤ 1+u := hbtop
        _ = (1-u/a)*Real.exp (L*(a+1)) := htop.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlarge hLpos)) hb.le
    · have hs : 17/20*a ≤ v := by
        nlinarith [mul_nonneg hap.le (show 0 ≤ a/4-u by linarith)]
      have hcoeff : L*(1+u)^2 ≤ (u/a)*(a+1+v)/2 := by
        have h : 37/20*a ≤ a+1+v := by linarith
        have he' : (u/a)*a = u := div_mul_cancel₀ _ hap.ne'
        nlinarith only [mul_le_mul_of_nonneg_left h (div_nonneg hu hap.le), he',hLu]
      have hx : b^2 ≤ (1+u)^2 - (u/a)*((a+1)^2-v^2) := by
        have h1 : 0 ≤ b^2-(1-u/a) := by
          apply (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hd0)).mp
          nlinarith only [he, mul_nonneg (div_nonneg hu hap.le) (by linarith : 0≤v^2-a*(a-u))]
        have h2 := mul_nonneg h1 (show 0≤d^2-1 by nlinarith only [hd1, sq_nonneg (d-1)])
        nlinarith only [h2, he, div_mul_cancel₀ u hap.ne', congrArg (fun x => u*x) (div_mul_cancel₀ u hap.ne'),
          congrArg (fun x => a*x) (div_mul_cancel₀ u hap.ne')]
      have hdiff := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ a+1-v by linarith)
      have ht : (1+u)*(b - (1+u)) ≤ -(1+u)^2 * (L*(a+1-v)) := by
        nlinarith only [hdiff,hx,sq_nonneg (b-(1+u))]
      have ht' : b ≤ (1+u)*(1-L*(a+1-v)) := by
        apply (mul_le_mul_iff_right₀ h1u).mp
        nlinarith only [ht]
      calc
        b ≤ (1+u)*(1-L*(a+1-v)) := ht'
        _ ≤ (1+u)*Real.exp (-(L*(a+1-v))) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(L*(a+1-v)))]) h1u.le
        _ = _ := by
          conv_lhs => rw [← htop]
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring

private lemma radial_product {a u : ℝ} (ha : 6 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 3/2)
    (s : Multiset ℂ) (hsep : ∀ w ∈ s, 1 ≤ ‖(a:ℂ)-w‖) :
    let L := (Real.log (1+u)-Real.log (1-u/a))/(a+1)
    ‖(s.map (fun w => 1-(u:ℂ)/((a:ℂ)-w))).prod‖ ≤
      Real.exp ((s.card:ℝ)*Real.log (1-u/a)+L*(s.map norm).sum) := by
  let L := (Real.log (1+u)-Real.log (1-u/a))/(a+1)
  have hp : 0 < 1-u/a := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have h1 := radial_factor ha hu hu' w (hsep w (by simp))
    change _ ≤ (1-u/a)*Real.exp (L*‖w‖) at h1
    have h2 := ih (fun v hv => hsep v (Multiset.mem_cons_of_mem hv))
    change _ ≤ Real.exp ((s.card:ℝ)*Real.log (1-u/a)+L*(s.map norm).sum) at h2
    change _ ≤ Real.exp (_*Real.log (1-u/a)+L*_) 
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, Multiset.sum_cons, norm_mul]
    apply (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hp.le (Real.exp_pos _).le)).trans
    conv_lhs => rw [← Real.exp_log hp]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (le_of_eq (by simp only [Real.log_exp]; ring))

/-- The complete local radial bound, for the full product and each single
omission. This is the companion to `exterior_bulk_radial_six`. -/
theorem exterior_local_radial {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a u : ℝ}
    (ha : 6 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 3/2) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots
    let F := fun w : ℂ => 1-(u:ℂ)/((a:ℂ)-w)
    let B := Real.exp (-(((n:ℝ)-1)/a)*(6/7)*(u-Real.log (1+u)))
    ‖(s.map F).prod‖ ≤ B ∧ ∀ w ∈ s, ‖((s.erase w).map F).prod‖ ≤ B/(1-u/a) := by
  classical
  let s := (rootPoly z).derivative.roots
  let m := (n:ℝ)-1
  let L := (Real.log (1+u)-Real.log (1-u/a))/(a+1)
  let E := -(m/a)*(6/7)*(u-Real.log (1+u))
  have hap : 0 < a := by linarith
  have hp : 0 < 1-u/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith))
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hL : 0 ≤ L := by
    apply le_trans _ (radial_secant_slopes ha hu hu').1
    exact div_nonneg hu (mul_nonneg hap.le (by linarith))
  have hc : (s.card:ℝ) = m := by
    dsimp [s,m]
    rw [BorceaVariance.roots_card, Polynomial.natDegree_derivative]
    simp [rootPoly, Nat.cast_sub (by omega : 1 ≤ n)]
  have hnorm := critical_convex_average hn z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean, div_self (by linarith : (n:ℝ) ≠ 0), div_le_one (by linarith)] at hnorm
  change (s.map norm).sum ≤ m at hnorm
  have hs (w : ℂ) (hw : w ∈ s) : 1 ≤ ‖(a:ℂ)-w‖ := by
    simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw)
  have hlog : u-Real.log (1+u) ≥ 0 := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+u)]
  have hcoef : (6/7)/a ≤ 1/(a+1) := by
    rw [div_le_div_iff₀ hap (by linarith)]; linarith
  have hmain : Real.log (1-u/a) + L ≤ -((6/7)/a)*(u-Real.log (1+u)) := by
    calc
      _ = (a*Real.log (1-u/a)+Real.log (1+u))/(a+1) := by dsimp [L]; field_simp; ring
      _ ≤ (-u+Real.log (1+u))/(a+1) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hap.le,
          div_mul_cancel₀ u hap.ne']
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcoef hlog
        rw [one_div] at h
        rw [div_eq_inv_mul (-u+Real.log (1+u))]
        nlinarith only [h]
  have hbase : m*Real.log (1-u/a) + L*m ≤ E := by
    have h := mul_le_mul_of_nonneg_left hmain hm
    rw [div_eq_mul_inv (6/7)] at h
    dsimp [E]; rw [div_eq_mul_inv m]
    nlinarith only [h]
  constructor
  · apply (radial_product ha hu hu' s hs).trans (Real.exp_le_exp.mpr _)
    change (s.card:ℝ)*Real.log (1-u/a)+L*(s.map norm).sum ≤ E
    rw [hc]; linarith only [mul_le_mul_of_nonneg_left hnorm hL, hbase]
  · intro w hw
    change w ∈ s at hw
    apply (radial_product ha hu hu' (s.erase w)
      (fun v hv => hs v (Multiset.mem_of_mem_erase hv))).trans
    change Real.exp (_*Real.log (1-u/a)+L*_) ≤ Real.exp E / (1-u/a)
    conv_rhs => rw [← Real.exp_log hp, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have he := Multiset.cons_erase hw
    have hc' := congrArg (fun t : Multiset ℂ => (t.card:ℝ)) he
    have hs' := congrArg (fun t : Multiset ℂ => (t.map norm).sum) he
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hc'
    simp only [Multiset.map_cons, Multiset.sum_cons] at hs'
    rw [hc] at hc'
    have hrest : ((s.erase w).map norm).sum ≤ m := by linarith [norm_nonneg w]
    nlinarith only [mul_le_mul_of_nonneg_left hrest hL, hbase,
      congrArg (fun x => x*Real.log (1-u/a)) hc']

end Borcea
