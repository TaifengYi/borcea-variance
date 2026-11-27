import Borcea.ExteriorRadial

namespace Borcea

private lemma radial_square (a u : ℝ) (ha : a≠0) (w : ℂ) (hd : (a:ℂ)-w≠0) :
    ‖1-(u:ℂ)/((a:ℂ)-w)‖^2*‖(a:ℂ)-w‖^2 =
    (1-u/a)*‖(a:ℂ)-w‖^2+(u/a)*(‖w‖^2-a*(a-u)) := by
  have e : 1-(u:ℂ)/((a:ℂ)-w)=((a:ℂ)-w-u)/((a:ℂ)-w) := by field_simp
  rw [e,norm_div,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_im,Complex.sub_re,
    Complex.ofReal_im,Complex.ofReal_re]
  field_simp; ring

/-- Single-factor logarithmic envelope on the middle interval of inner_drift.tex. -/
private lemma radial_middle_factor {a u : ℝ} (ha : 6≤a) (hu : 1≤u) (hu' : u≤4)
    (w : ℂ) (hd : 1≤‖(a:ℂ)-w‖) :
    ‖1-(u:ℂ)/((a:ℂ)-w)‖ ≤
      Real.exp (-(u/a)+(Real.log (1+u)+u/a)/a*‖w‖) := by
  let v := ‖w‖
  let d := ‖(a:ℂ)-w‖
  let b := ‖1-(u:ℂ)/((a:ℂ)-w)‖
  let t := u/a
  let L := (Real.log (1+u)+t)/a
  have hap : 0<a := by linarith
  have hup : 0≤u := by linarith
  have hu1 : 0<1+u := by linarith
  have ht : 0≤t := div_nonneg hup hap.le
  have hta : t*a=u := div_mul_cancel₀ u hap.ne'
  have hLa : L*a=Real.log (1+u)+t := div_mul_cancel₀ _ hap.ne'
  have hdp : 0<d := zero_lt_one.trans_le hd
  have hlog := Real.le_log_one_add_of_nonneg hup
  have hlogt : t≤Real.log (1+u) := by
    apply le_trans _ hlog
    dsimp [t]
    rw [div_le_div_iff₀ hap (by linarith)]
    nlinarith only [mul_nonneg hup (show 0≤2*a-u-2 by linarith)]
  have hLp : 0≤L := div_nonneg (by linarith only [hlogt,ht]) hap.le
  have hL : (1+u)*L≤2 := by
    have hex := Real.sum_le_exp_of_nonneg (x:=5/3) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at hex
    have hh : Real.log (1+u)≤5/3 := (Real.log_le_iff_le_exp hu1).mpr (by linarith)
    have ht' : t≤2/3 := (div_le_iff₀ hap).mpr (by linarith)
    apply (mul_le_mul_iff_left₀ hap).mp
    rw [mul_assoc,hLa]
    nlinarith only [mul_le_mul (show 1+u≤5 by linarith) (show Real.log (1+u)+t≤7/3 by linarith)
      (by linarith only [ht,hlogt]) (by norm_num : (0:ℝ)≤5),ha]
  have hlow : t/a≤L := by
    dsimp only [L]; apply div_le_div_of_nonneg_right _ hap.le
    linarith only [hlogt,ht]
  have hv : 0≤v := norm_nonneg _
  have hb : 0≤b := norm_nonneg _
  have hbase := radial_square a u hap.ne' w (norm_pos_iff.mp hdp)
  change b^2*d^2=(1-t)*d^2+t*(v^2-a*(a-u)) at hbase
  change b≤Real.exp (-t+L*v)
  have hdu : d≤a+v := by simpa [d,v,abs_of_pos hap] using norm_sub_le (a:ℂ) w
  by_cases hneg : v^2≤a*(a-u)
  · have hval : b≤1-u/(a+v) := by
      have hav : 0<a+v := by linarith
      have hid : (1-u/(a+v))^2*(a+v)^2=(1-t)*(a+v)^2+t*(v^2-a*(a-u)) := by dsimp [t]; field_simp; ring
      have hs : b^2≤1-t := by
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hdp)).mp
        nlinarith only [hbase,mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hneg)]
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (sub_nonneg.mpr ((div_le_one hav).mpr (by linarith)))
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hav)).mp
      nlinarith only [hbase,hid,mul_nonneg (sub_nonneg.mpr hs)
        (sub_nonneg.mpr (pow_le_pow_left₀ hdp.le hdu 2))]
    apply hval.trans (le_trans _ (Real.add_one_le_exp _))
    have he : 1-u/(a+v) ≤ 1-t+(t/a)*v := by
      dsimp only [t]; field_simp
      nlinarith only [mul_nonneg hup (sq_nonneg v)]
    linarith only [he,mul_le_mul_of_nonneg_right hlow hv]
  have hv2 : a/2≤v := by
    by_contra! hc
    have hh := mul_nonneg (show 0≤a/2-v by linarith) (show 0≤a/2+v by linarith)
    nlinarith only [hh,hneg,mul_nonneg hap.le (show 0≤3*a/4-u by linarith)]
  have hpos : 0≤ -t+L*v := by nlinarith only [hLa,hlogt,mul_le_mul_of_nonneg_left hv2 hLp]
  by_cases hble : b≤1
  · exact hble.trans (Real.one_le_exp hpos)
  have htop : b≤1+u := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_div,Complex.norm_real,Real.norm_of_nonneg hup]
    exact add_le_add_right (div_le_self hup hd) _
  by_cases hva : a≤v
  · apply htop.trans
    rw [←Real.exp_log hu1]
    apply Real.exp_le_exp.mpr
    linarith only [hLa,mul_le_mul_of_nonneg_left hva hLp]
  let s := a-v
  have hsp : 0<s := sub_pos.mpr (lt_of_not_ge hva)
  have hs : s≤d := by
    have h := norm_sub_le_norm_sub_add_norm_sub (a:ℂ) w (0:ℂ)
    simp only [sub_zero,Complex.norm_real,Real.norm_of_nonneg hap.le] at h
    change a-v≤d; linarith only [h]
  have hh : d^2<v^2-a*(a-u) := by
    have h1 : 1<b^2 := by nlinarith only [hble,sq_nonneg (b-1)]
    have hD := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hdp)
    by_contra! hc
    nlinarith only [hbase,hD,mul_le_mul_of_nonneg_left hc ht]
  have hsu : 2*s≤u := by
    have h := (pow_le_pow_left₀ hsp.le hs 2).trans hh.le
    dsimp only [s] at *
    apply (mul_le_mul_iff_left₀ hap).mp
    nlinarith only [h]
  have hline : b≤1+u-2*s := by
    by_cases hs1 : 1≤s
    · have hval : b≤u/s-1 := by
        have hid : (u/s-1)^2*s^2=(1-t)*s^2+t*(v^2-a*(a-u)) := by
          dsimp only [t,s]; field_simp [show a-v≠0 from hsp.ne']; ring
        have h1 : 0≤b^2-(1-t) := by nlinarith only [hble,sq_nonneg (b-1),ht]
        apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (sub_nonneg.mpr ((one_le_div hsp).mpr (by linarith)))
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hsp)).mp
        nlinarith only [hbase,hid,mul_nonneg h1 (sub_nonneg.mpr (pow_le_pow_left₀ hsp.le hs 2))]
      apply hval.trans
      rw [sub_le_iff_le_add,div_le_iff₀ hsp]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (show 0≤u-2*s by linarith)]
    · have h1 : 0≤b^2-(1-t) := by nlinarith only [hble,sq_nonneg (b-1),ht]
      have hd2 : 1≤d^2 := by nlinarith only [hd,sq_nonneg (d-1)]
      have hbd : b^2 ≤ (1-t)+t*(v^2-a*(a-u)) := by
        nlinarith only [hbase,mul_nonneg h1 (sub_nonneg.mpr hd2)]
      have ht1 : 0≤t*s := mul_nonneg ht hsp.le
      have hfactor := mul_nonneg (show 0≤1-s by linarith) (show 0≤2*u+t-(4-t)*s by nlinarith only [hsu,ht,ht1])
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by linarith only [hsu])
      dsimp only [s] at *
      nlinarith only [hbd,hfactor,hta,congrArg (fun x => u*x) hta,congrArg (fun x => a*x) hta,
        congrArg (fun x => v*x) hta]
  calc
    b ≤ 1+u-2*s := hline
    _ ≤ (1+u)*(1+ -(L*s)) := by nlinarith only [mul_le_mul_of_nonneg_right hL hsp.le]
    _ ≤ (1+u)*Real.exp (-(L*s)) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(L*s))]) hu1.le
    _ = _ := by
      conv_lhs => rw [←Real.exp_log hu1,←Real.exp_add]
      congr 1; dsimp only [s]; nlinarith only [hLa]

private lemma sum_radial_factors {n : ℕ} (hn : 2≤n) (z : Fin n → ℂ) {a u t L : ℝ}
    (hL : 0≤L) (hmean : ∑ i, ‖z i‖=n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w)
    (factor : ∀ w : ℂ, 1≤‖(a:ℂ)-w‖ → ‖1-(u:ℂ)/((a:ℂ)-w)‖≤Real.exp (-t+L*‖w‖)) :
    let s := (rootPoly z).derivative.roots
    let F := fun w : ℂ => 1-(u:ℂ)/((a:ℂ)-w)
    ‖(s.map F).prod‖ ≤ Real.exp (((n:ℝ)-1)*(-t+L)) ∧
    ∀ w∈s, ‖((s.erase w).map F).prod‖ ≤ Real.exp (((n:ℝ)-1)*(-t+L)+t) := by
  intro s F
  have hnR : 2≤(n:ℝ) := by exact_mod_cast hn
  have hcard : (s.card:ℝ)=(n:ℝ)-1 := by
    dsimp [s]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]
    simp [rootPoly,Nat.cast_sub (by omega : 1≤n)]
  have hs (w : ℂ) (hw : w∈s) : 1≤‖(a:ℂ)-w‖ := by
    simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw)
  have hnorm := critical_convex_average hn z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean,div_self (by linarith : (n:ℝ)≠0),div_le_one (by linarith)] at hnorm
  change (s.map norm).sum≤(n:ℝ)-1 at hnorm
  have prod (c : Multiset ℂ) (sep : ∀ w∈c,1≤‖(a:ℂ)-w‖) :
      ‖(c.map F).prod‖≤Real.exp (-(c.card:ℝ)*t+L*(c.map norm).sum) := by
    induction c using Multiset.induction_on with
    | empty => simp
    | cons w c ih =>
      have h := mul_le_mul (factor w (sep _ (by simp))) (ih (fun v hv => sep v (Multiset.mem_cons_of_mem hv)))
        (norm_nonneg _) (Real.exp_pos _).le
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Multiset.card_cons,
        Nat.cast_add,Nat.cast_one,norm_mul]
      rw [←Real.exp_add] at h
      exact h.trans_eq (by congr 1; ring)
  constructor
  · apply (prod s hs).trans (Real.exp_le_exp.mpr ?_)
    rw [hcard]
    nlinarith only [mul_le_mul_of_nonneg_left hnorm hL]
  · intro w hw
    apply (prod (s.erase w) (fun v hv => hs v (Multiset.mem_of_mem_erase hv))).trans (Real.exp_le_exp.mpr ?_)
    have hc := congrArg (fun c : Multiset ℂ => (c.card:ℝ)) (Multiset.cons_erase hw)
    have he := congrArg (fun c : Multiset ℂ => (c.map norm).sum) (Multiset.cons_erase hw)
    simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,hcard] at hc
    simp only [Multiset.map_cons,Multiset.sum_cons] at he
    have hu : ((s.erase w).map norm).sum≤(n:ℝ)-1 := by linarith only [he,hnorm,norm_nonneg w]
    nlinarith only [mul_le_mul_of_nonneg_left hu hL,congrArg (fun x => x*t) hc]

/-- The second archived envelope for every full and singly omitted critical
product on 1 ≤ u ≤ 4. -/
theorem exterior_drift_middle_radial {n : ℕ} (hn : 2≤n) (z : Fin n → ℂ) {a u : ℝ}
    (ha : 6≤a) (hu : 1≤u) (hu' : u≤4) (hmean : ∑ i, ‖z i‖=n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots
    let F := fun w : ℂ => 1-(u:ℂ)/((a:ℂ)-w)
    let E := -(((n:ℝ)-1)/a)*(u-u/a-Real.log (1+u))
    ‖(s.map F).prod‖ ≤ Real.exp E ∧ ∀ w∈s, ‖((s.erase w).map F).prod‖ ≤ Real.exp (E+u/a) := by
  have hl : 0≤(Real.log (1+u)+u/a)/a := by
    positivity [Real.log_nonneg (show 1≤1+u by linarith), show 0<a by linarith, show 0<u by linarith]
  have h := sum_radial_factors hn z hl hmean hsep (radial_middle_factor ha hu hu')
  have he : ((n:ℝ)-1)*(-(u/a)+(Real.log (1+u)+u/a)/a) =
    -(((n:ℝ)-1)/a)*(u-u/a-Real.log (1+u)) := by ring
  simpa only [he] using h

private lemma radial_tail_factor {a u : ℝ} (ha : 6≤a) (hu : 4≤u) (hua : u≤a)
    (w : ℂ) (hd : 1≤‖(a:ℂ)-w‖) :
    ‖1-(u:ℂ)/((a:ℂ)-w)‖ ≤ Real.exp (-(u/a)+(Real.log (1+u)+2*u/a)/a*‖w‖) := by
  let v := ‖w‖
  let L := (Real.log (1+u)+2*u/a)/a
  have hap : 0<a := by linarith
  have hup : 0<u := by linarith
  have ht : 0≤u/a := div_nonneg hup.le hap.le
  have hta := div_mul_cancel₀ u hap.ne'
  have hLa : L*a=Real.log (1+u)+2*u/a := div_mul_cancel₀ _ hap.ne'
  have hLp : 0<L := div_pos (by positivity [Real.log_nonneg (show 1≤1+u by linarith)]) hap
  have hdp : 0<‖(a:ℂ)-w‖ := zero_lt_one.trans_le hd
  have htop : ‖1-(u:ℂ)/((a:ℂ)-w)‖ ≤ 1+u := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_div,Complex.norm_real,Real.norm_of_nonneg hup.le]
    exact add_le_add_right (div_le_self hup.le hd) _
  by_cases hg : Real.log (1+u)≤ -(u/a)+L*v
  · exact htop.trans ((Real.exp_log (by linarith : 0<1+u)).symm.le.trans (Real.exp_le_exp.mpr hg))
  have hden : u/a ≤ L*‖(a:ℂ)-w‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (a:ℂ) w (0:ℂ)
    simp only [sub_zero,Complex.norm_real,Real.norm_of_nonneg hap.le] at h
    change a≤‖(a:ℂ)-w‖+v at h
    rw [mul_div_assoc] at hLa
    nlinarith only [hLa,hg,mul_le_mul_of_nonneg_left h hLp.le]
  have he : 1-(u:ℂ)/((a:ℂ)-w) = ((1-u/a:ℝ):ℂ)-((u/a:ℝ):ℂ)*(w/((a:ℂ)-w)) := by
    have hane : (a:ℂ)≠0 := by exact_mod_cast hap.ne'
    have hwne := norm_pos_iff.mp hdp
    push_cast; field_simp; ring
  rw [he]
  apply (norm_sub_le _ _).trans (le_trans _ (Real.add_one_le_exp _))
  simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hap).mpr hua)),abs_of_nonneg ht,
    abs_of_nonneg hup.le,abs_of_nonneg hap.le]
  have h := (div_le_iff₀ hdp).mpr hden
  have he2 : (u/a)*(v/‖(a:ℂ)-w‖)=((u/a)/‖(a:ℂ)-w‖)*v := by ring
  change 1-u/a+(u/a)*(v/‖(a:ℂ)-w‖)≤ -(u/a)+L*v+1
  rw [he2]
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg w)]

/-- A logarithmic long-interval envelope with explicit dependence on a, for
tail integration past four. -/
theorem exterior_drift_long_radial {n : ℕ} (hn : 2≤n) (z : Fin n → ℂ) {a u : ℝ}
    (ha : 6≤a) (hu : 4≤u) (hua : u≤a) (hmean : ∑ i, ‖z i‖=n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots
    let F := fun w : ℂ => 1-(u:ℂ)/((a:ℂ)-w)
    let E := -(((n:ℝ)-1)/a)*(u-2*u/a-Real.log (1+u))
    ‖(s.map F).prod‖ ≤ Real.exp E ∧ ∀ w∈s, ‖((s.erase w).map F).prod‖ ≤ Real.exp (E+u/a) := by
  have hl : 0≤(Real.log (1+u)+2*u/a)/a := by
    positivity [Real.log_nonneg (show 1≤1+u by linarith), show 0<a by linarith, show 0<u by linarith]
  have h := sum_radial_factors hn z hl hmean hsep (radial_tail_factor ha hu hua)
  have he : ((n:ℝ)-1)*(-(u/a)+(Real.log (1+u)+2*u/a)/a) =
    -(((n:ℝ)-1)/a)*(u-2*u/a-Real.log (1+u)) := by ring
  simpa only [he] using h

end Borcea
