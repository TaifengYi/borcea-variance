import Borcea.EndpointReduction
import Borcea.Exterior

/-! The far-pair comparison from `modules/baseline_aca7e05183/root_pair.tex`,
with a direct algebraic bound for its smaller quadratic root. -/

namespace Borcea

open Polynomial Metric

private theorem pair_factor {l k : ℝ} (d : ℂ) (hk : 0 < k) (hl : k < 2*l) :
    ∃ v t : ℂ, ‖v‖^2 ≤ 2*l*k ∧
      ∀ w : ℂ, w^2 + (2*(l:ℂ)-d)*w - (k:ℂ)*d = (w-v)*(w-t) := by
  let b : ℂ := d-2*(l:ℂ)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 + 4*(k:ℂ)*d) zero_lt_two
  let v := (b+s)/2
  let t := (b-s)/2
  have hsum : v+t = b := by dsimp [v,t]; ring
  have hprod : v*t = -(k:ℂ)*d := by
    dsimp [v,t]
    linear_combination -hs/4
  have hfactor (w : ℂ) : w^2 + (2*(l:ℂ)-d)*w - (k:ℂ)*d = (w-v)*(w-t) := by
    dsimp [b] at hsum
    linear_combination w*hsum-hprod
  by_cases hv : ‖v‖^2 ≤ 2*l*k
  · exact ⟨v,t,hv,hfactor⟩
  refine ⟨t,v,?_,fun w => (hfactor w).trans (mul_comm _ _)⟩
  have he : (v+(k:ℂ))*t = -(k:ℂ)*(v+2*l) := by
    dsimp [b] at hsum
    linear_combination hprod + (k:ℂ)*hsum
  have he' := congrArg Complex.normSq he
  simp only [map_mul,Complex.normSq_neg,Complex.normSq_ofReal] at he'
  have hid : 2*l*k * Complex.normSq (v+(k:ℂ)) -
      k^2 * Complex.normSq (v+2*(l:ℂ)) =
      (2*l*k-k^2)*(Complex.normSq v -2*l*k) := by
    simp [Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  rw [← Complex.normSq_eq_norm_sq] at hv ⊢
  have hpos : 0 < (2*l*k-k^2)*(Complex.normSq v-2*l*k) :=
    mul_pos (by nlinarith [mul_pos hk (sub_pos.mpr hl)]) (by linarith)
  by_contra! ht
  nlinarith [mul_nonneg (Complex.normSq_nonneg (v+(k:ℂ))) (sub_nonneg.mpr ht.le)]

/-- A quadratic of this form has a zero robust under a uniform perturbation of
size 1/80 on the unit disk when both roots have the far-pair coefficients. -/
private theorem pair_comparison {l k : ℝ} (d : ℂ) (hk : 0 < k) (hl : k < 2*l)
    (hsmall : 2*l*k ≤ (18/25:ℝ)^2) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (herror : ∀ w, ‖w‖ ≤ 1 → ‖f w-(w^2+(2*(l:ℂ)-d)*w-(k:ℂ)*d)‖ ≤ 1/80) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ f w = 0 := by
  obtain ⟨v,t,hv,hfactor⟩ := pair_factor d hk hl
  have hv' : ‖v‖ ≤ 18/25 := by nlinarith [norm_nonneg v]
  let D := dist v t
  obtain ⟨R,hR,hRmax,hgap⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 7/25 ∧ 1/80 ≤ R*|D-R| := by
    by_cases h : D ≤ 23/100
    · refine ⟨7/25,by norm_num,le_rfl,?_⟩
      rw [abs_of_nonpos (by linarith)]; linarith
    · refine ⟨23/200,by norm_num,by norm_num,?_⟩
      rw [abs_of_nonneg (by linarith)]; linarith
  have hsub : closedBall v R ⊆ closedBall 0 1 := by
    intro w hw
    rw [mem_closedBall,dist_zero_right]
    have h := dist_triangle w v 0
    simp only [dist_zero_right] at h
    have hr := mem_closedBall.mp hw
    linarith
  let g (w : ℂ) := (w-v)*(w-t)
  have hg : Differentiable ℂ g := by dsimp [g]; fun_prop
  have hfg (w : ℂ) (hw : w ∈ sphere v R) : ‖f w-g w‖ ≤ ‖g w‖ := by
    have hr := mem_sphere.mp hw
    have hden : |D-R| ≤ ‖w-t‖ := by
      apply abs_le.mpr
      have h₁ := dist_triangle v w t
      have h₂ := dist_triangle w t v
      rw [dist_comm v w,hr,dist_eq_norm w t] at h₁
      rw [hr,dist_comm t v,dist_eq_norm w t] at h₂
      dsimp [D]; constructor <;> linarith
    have hu : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hsub (sphere_subset_closedBall hw)
    change ‖f w-(w-v)*(w-t)‖ ≤ ‖(w-v)*(w-t)‖
    have he := herror w hu
    rw [hfactor] at he
    rw [norm_mul, ← dist_eq_norm w v,hr]
    exact he.trans (hgap.trans (mul_le_mul_of_nonneg_left hden hR.le))
  obtain ⟨w,hw,hwf⟩ := disk_zero_inclusion hR (hf.mono hsub) hg.differentiableOn hfg
    (mem_closedBall_self hR.le) (show g v=0 by simp [g])
  exact ⟨w,by simpa [mem_closedBall] using hsub hw,hwf⟩

/-- An ordinary companion within two units consumes enough of the radius
budget to put the differentiated polynomial within 1/80 of its pair quadratic. -/
theorem critical_in_disk_far_pair {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ)
    (i j : Fin n) (hji : j ≠ i) {a : ℝ} (hi : z i = (a : ℂ))
    (ha : 240*((n:ℝ)-2*a+2) ≤ n*(3*a-n-3)) (hj : dist (z j) (z i) ≤ 2)
    (hsum : ∑ k, ‖z k‖ = n) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 := by
  classical
  let s := ((Finset.univ : Finset (Fin n)).erase i).erase j
  let d := z j-(a:ℂ)
  let S := ∑ k ∈ s, ‖z k‖
  have hnr : (149:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have hbase : 0 < 3*a-(n:ℝ)-3 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hnpos.le h]
  have ha' : 0 ≤ a := by linarith
  have hd : ‖d‖ ≤ 2 := by simpa only [hi,dist_eq_norm,d] using hj
  have hjmem : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hji]
  have htotal : a + ‖z j‖ + S = n := by
    have h₁ := Finset.add_sum_erase Finset.univ (fun k => ‖z k‖) (Finset.mem_univ i)
    have h₂ := Finset.add_sum_erase _ (fun k => ‖z k‖) hjmem
    rw [← h₂,hi,Complex.norm_real,Real.norm_of_nonneg ha',hsum] at h₁
    dsimp [S,s]; linarith
  have haabs : ‖(a:ℂ)‖ = a := by simp [Real.norm_of_nonneg ha']
  have hcomp : a ≤ ‖z j‖+2 := by
    have h := norm_sub_norm_le (a:ℂ) (z j)
    rw [haabs,norm_sub_rev] at h
    linarith
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS' : S ≤ n-2*a+2 := by linarith
  have hgap : 0 < a-1-S := by linarith
  have hratio : 240*S ≤ (n:ℝ)*(a-1-S) := by
    linarith [mul_le_mul_of_nonneg_left (show 3*a-(n:ℝ)-3 ≤ a-1-S by linarith) hnpos.le]
  have hrad (k : Fin n) (hk : k ∈ s) : ‖z k‖ ≤ S := Finset.single_le_sum
    (fun _ _ => norm_nonneg _) hk
  have hsep (w : ℂ) (hw : ‖w‖ ≤ 1) (k : Fin n) (hk : k ∈ s) :
      a-1-S ≤ ‖(a:ℂ)+w-z k‖ := by
    have h₁ := norm_sub_norm_le ((a:ℂ)+w) (z k)
    have h₂ := norm_sub_norm_le (a:ℂ) (-w)
    rw [haabs,norm_neg,sub_neg_eq_add] at h₂
    linarith [hrad k hk]
  have hden (w : ℂ) (hw : ‖w‖ ≤ 1) (k : Fin n) (hk : k ∈ s) :
      (a:ℂ)+w-z k ≠ 0 := norm_ne_zero_iff.mp (hgap.trans_le (hsep w hw k hk)).ne'
  let l := a/(n:ℝ)
  let k := a/((n:ℝ)-1)
  let e : ℂ := ((n:ℂ)-1)/(n:ℂ)*d
  let J (w : ℂ) := ∑ m ∈ s, z m/((a:ℂ)+w-z m)
  let Q (w : ℂ) := w^2+(2*(l:ℂ)-e)*w-(k:ℂ)*e
  let F (w : ℂ) := Q w + w*(w-d)/(n:ℂ)*J w
  have hJ : DifferentiableOn ℂ J (closedBall 0 1) := by
    apply DifferentiableOn.fun_sum
    intro m hm
    apply (differentiableOn_const (z m)).div
    · fun_prop
    · intro w hw; exact hden w (by simpa [mem_closedBall] using hw) m hm
  have hF : DifferentiableOn ℂ F (closedBall 0 1) := by
    dsimp only [F,Q]; fun_prop
  have hJbound (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖J w‖ ≤ S/(a-1-S) := by
    apply (norm_sum_le _ _).trans
    dsimp only [S]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro m hm
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hgap (hsep w hw m hm)
  have herr (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖F w-(w^2+(2*(l:ℂ)-e)*w-(k:ℂ)*e)‖ ≤ 1/80 := by
    change ‖Q w+w*(w-d)/(n:ℂ)*J w-Q w‖ ≤ _
    rw [add_sub_cancel_left,norm_mul,norm_div,norm_mul,Complex.norm_natCast]
    have hd' : ‖w-d‖ ≤ 3 := by linarith [norm_sub_le w d]
    have hu : ‖w‖*‖w-d‖ ≤ 3 := by
      simpa using (mul_le_mul hw hd' (norm_nonneg _) zero_le_one)
    apply (mul_le_mul (div_le_div_of_nonneg_right hu hnpos.le) (hJbound w hw)
      (norm_nonneg _) (by positivity)).trans
    rw [div_mul_div_comm,div_le_iff₀ (mul_pos hnpos hgap)]
    linarith
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  have hl : k < 2*l := by
    dsimp [k,l]
    rw [← mul_div_assoc,div_lt_div_iff₀ (by linarith) hnpos]
    nlinarith [mul_pos (show 0 < a by linarith) (show 0 < (n:ℝ)-2 by linarith)]
  have hlb : l ≤ 507/1000 := (div_le_iff₀ hnpos).mpr (by linarith)
  have hkb : k ≤ 511/1000 := (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr (by linarith)
  have hsmall : 2*l*k ≤ (18/25:ℝ)^2 := by
    nlinarith [mul_le_mul hlb hkb hk.le (by norm_num)]
  obtain ⟨w,hw,hzero⟩ := pair_comparison e hk hl hsmall F hF herr
  let H : Polynomial ℂ := ∏ m ∈ s, (X-C (z m))
  let x : ℂ := (a:ℂ)+w
  have hH : H.derivative.eval x = H.eval x * ∑ m ∈ s, (x-z m)⁻¹ := by
    simpa only [H,eval_prod,eval_sub,eval_X,eval_C] using derivative_unmarked s z x (hden w hw)
  have hp : rootPoly z = (X-C (z i))*((X-C (z j))*H) := by
    unfold rootPoly
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hjmem]
  have hx : x-z i = w := by simp [x,hi]
  have hx' : x-z j = w-d := by dsimp [x,d]; ring
  have hdv : (rootPoly z).derivative.eval x =
      H.eval x * ((2*w-d)+w*(w-d)*(∑ m ∈ s, (x-z m)⁻¹)) := by
    rw [hp,derivative_mul,derivative_mul]
    simp only [derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,
      hx,hx',hH]
    ring
  have hcard : (s.card:ℂ) = (n:ℂ)-2 := by
    have hh : s.card+2=n := by
      dsimp [s]; rw [Finset.card_erase_of_mem hjmem]; simp; omega
    exact_mod_cast (show (s.card:ℤ)=(n:ℤ)-2 by omega)
  have hJid : x*(∑ m ∈ s, (x-z m)⁻¹) = (n:ℂ)-2+J w := by
    calc
      _ = ∑ m ∈ s, (1+z m/(x-z m)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have he : x-z m ≠ 0 := hden w hw m hm
        field_simp; ring
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hcard,J,x]
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hnC' : (n:ℂ)-1 ≠ 0 := by exact_mod_cast (show (n:ℝ)-1 ≠ 0 by linarith)
  have hQ : (n:ℂ)*Q w =
      x*(2*w-d) + w*(w-d)*((n:ℂ)-2) := by
    dsimp only [Q,l,k,e,x]
    push_cast
    field_simp
    ring
  have hfull : x*(rootPoly z).derivative.eval x = H.eval x*((n:ℂ)*F w) := by
    rw [hdv]
    dsimp only [F]
    rw [mul_add (n:ℂ),hQ]
    have hcancel : (n:ℂ)*(w*(w-d)/(n:ℂ)*J w) = w*(w-d)*J w := by field_simp
    rw [hcancel]
    linear_combination H.eval x*w*(w-d)*hJid
  have hxne : x ≠ 0 := by
    intro hz
    have he : w = -(a:ℂ) := by dsimp [x] at hz; linear_combination hz
    rw [he,norm_neg,haabs] at hw
    linarith
  rw [hzero,mul_zero,mul_zero] at hfull
  refine ⟨x,(mul_eq_zero.mp hfull).resolve_left hxne,?_⟩
  simpa [dist_comm (z i),dist_eq_norm,hx] using hw

/-- A certificate-free far-pair exterior starting at
`(n²+243n+480)/(3n+480)` normalized radius. -/
theorem critical_in_disk_pair_threshold {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) {a : ℝ} (hi : z i = (a:ℂ)) (ha : 240*((n:ℝ)-2*a+2) ≤ n*(3*a-n-3))
    (hsum : ∑ k, ‖z k‖ = n) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 := by
  by_cases h : ∃ j, j ≠ i ∧ dist (z j) (z i) ≤ 2
  · obtain ⟨j,hji,hj⟩ := h
    exact critical_in_disk_far_pair hn z i j hji hi ha hj hsum
  · apply critical_in_disk_of_isolated (by omega) z i 0 zero_lt_one
      (by simpa only [dist_zero_right,mul_one] using hsum)
    intro j hj
    simpa only [mul_one,dist_comm (z i)] using
      (lt_of_not_ge (fun he => h ⟨j,hj,he⟩) : 2 < dist (z j) (z i))

/-- The uniform exterior intervals starting at 3n/7 or n/3+28. -/
theorem critical_in_disk_three_sevenths {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) {a : ℝ} (hi : z i = (a:ℂ))
    (ha : 3*(n:ℝ) ≤ 7*a ∨ (n:ℝ)+84 ≤ 3*a)
    (hsum : ∑ k, ‖z k‖ = n) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 := by
  apply critical_in_disk_pair_threshold hn z i hi _ hsum
  have hnr : (149:ℝ) ≤ n := by exact_mod_cast hn
  rcases ha with ha|ha
  · nlinarith [mul_nonneg (sub_nonneg.mpr hnr)
      (show 0 ≤ 3*a-(n:ℝ)-3-(2*149/7-3) by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity)
      (show 0 ≤ 3*a-(n:ℝ)-3-81 by linarith)]

/-- The exterior comparison at an arbitrary geometric median and every
exponent p ≥ 1. -/
theorem markedBound_exterior_pair_threshold {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ) (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    {r : ℝ} (hsum : ∑ j, dist (z j) c = (n:ℝ)*r)
    (ha : ((n:ℝ)^2+243*n+480)*r ≤ (3*(n:ℝ)+480)*dist (z i) c)
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  apply MarkedBound.mono (p := 1) _ zero_lt_one hp
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hr : 0 < r
  · obtain ⟨y,k,hk,hy,hi,ht,_,hscale⟩ := normalize_at_mark_affine z i c hr hsum hm
    have hratio : (n:ℝ)^2+243*n+480 ≤ (3*(n:ℝ)+480)*(dist (z i) c/r) := by
      rwa [← mul_div_assoc,le_div_iff₀ hr]
    obtain ⟨ξ,hξ,hd⟩ := critical_in_disk_pair_threshold hn y i hi (by nlinarith only [hratio]) ht
    let w := ξ/k+c
    have hw : k*(w-c) = ξ := by simp [w,hk,mul_comm k]
    have hid := derivative_eval_affine z k c w
    rw [← hy,hw,hξ] at hid
    have hroot := (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero _ hk)
    rw [hy,← hw,hscale,div_le_iff₀ hr,one_mul] at hd
    intro d
    refine ⟨w,hroot,?_⟩
    simp only [Real.rpow_one]
    apply hd.trans ((le_div_iff₀ hnpos).mpr ?_)
    rw [mul_comm,← hsum]
    exact hm d
  · have hi := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
        dist_nonneg (x:=z j) (y:=c)) (Finset.mem_univ i)
    have hz : (n:ℝ)*r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnpos.le (le_of_not_gt hr)
    apply markedBound_of_near_median hn z i c hm
    rw [hsum] at hi ⊢
    have he : dist (z i) c = 0 := le_antisymm (hi.trans hz) dist_nonneg
    have hzero : (n:ℝ)*r = 0 := le_antisymm hz (dist_nonneg.trans hi)
    simp [he,hzero]

theorem EndpointViolation.radius_lt_three_sevenths {n : ℕ} (hn : 149 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (v : EndpointViolation z i a) :
    7*a < 3*(n:ℝ) ∧ 3*a < (n:ℝ)+84 := by
  have h : ¬ (3*(n:ℝ) ≤ 7*a ∨ (n:ℝ)+84 ≤ 3*a) := by
    intro he
    obtain ⟨w,hw,hd⟩ := critical_in_disk_three_sevenths hn z i v.mark_eq he v.total
    exact (v.outside w hw).not_ge hd
  simpa only [not_or,not_le] using h

end Borcea
