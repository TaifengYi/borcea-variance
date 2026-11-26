import Borcea.LowDegreeLogBounds
import BorceaVariance.SmallDegree.RadialLoss
import BorceaVariance.SmallDegree.TaoProduct
import QuadraticTangZhang.DyadicSoundness

namespace Borcea.LowDegreeCover.ReciprocalLoss
open BorceaVariance FiniteExclusions
open scoped ComplexConjugate

noncomputable def scatter {m : ℕ} (q : Fin m → ℂ) : ℝ :=
  ∑ j, (‖q j‖^2-secondMoment q)^2

theorem log_loss {m : ℕ} (hm : 0<m) (w : Configuration m) {sh : ℝ} (hs : secondMoment w.q≤sh) :
    scatter w.q/(2*secondMoment w.q) ≤ (m:ℝ)*Real.log sh +
      2*∑j, Real.log ‖(w.a:ℂ)-w.critical j‖ := by
  have hn (j : Fin m) : (w.a:ℂ)-w.critical j≠0 := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
  have hp (j) : 0<‖w.q j‖ := norm_pos_iff.mpr (reciprocal_ne_zero w.a w.critical hn j)
  have hu (j) := (reciprocal_norm_lt_one w.a w.critical w.far j).le
  have sp := secondMoment_reciprocal_pos hm w.a w.critical hn
  have s1 := (secondMoment_reciprocal_lt_one hm w.a w.critical w.far).le
  have logb := finite_log_loss (fun j => ‖w.q j‖^2) (fun j => sq_pos_of_pos (hp j))
    (fun j => by change ‖w.q j‖^2 ≤ 1; have hq : ‖w.q j‖≤1 := hu j; nlinarith [hp j,hq]) sp s1
    (sum_sq_eq_card_mul_secondMoment hm w.q)
  rw [Real.log_prod (fun j _ => (sq_pos_of_pos (hp j)).ne')] at logb
  simp only [Configuration.q,reciprocalFamily,norm_inv,Real.log_pow,Nat.cast_ofNat,Real.log_inv,
    mul_neg,Finset.sum_neg_distrib,← Finset.mul_sum] at logb
  have hmono := mul_le_mul_of_nonneg_left (Real.log_le_log sp hs) (Nat.cast_nonneg m)
  have logb' : -(2*∑j,Real.log ‖(w.a:ℂ)-w.critical j‖) ≤
    (m:ℝ)*Real.log (secondMoment w.q)-scatter w.q/(2*secondMoment w.q) := by
    simpa only [scatter,Configuration.q,reciprocalFamily,norm_inv] using logb
  change (m:ℝ)*Real.log (secondMoment w.q)≤(m:ℝ)*Real.log sh at hmono
  linarith only [logb',hmono]

def displacement (b : Box) : ℚ := max 0 (max (b.al*b.sl-b.rh) (b.rl-b.ah*b.sh))

def basic (m : ℕ) (b : Box) (V : ℚ) : ℚ :=
  if 0<V then (m:ℚ)*(displacement b)^2/(2*b.sh*V) else 0

theorem basic_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Box) {V : ℚ}
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (hV : secondMoment w.critical≤(V:ℝ))
    (hal : 0≤b.al) (hsl : 0≤b.sl) : (basic m b V:ℝ)≤scatter w.q/(2*secondMoment w.q) := by
  have hn (j : Fin m) : (w.a:ℂ)-w.critical j≠0 := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
  have sp : 0<secondMoment w.q := secondMoment_reciprocal_pos hm w.a w.critical hn
  obtain ⟨la,ua,lr,ur,ls,us⟩ := hb
  let d := ‖mean w.q-((w.a*secondMoment w.q:ℝ):ℂ)‖
  have hd : (displacement b:ℝ)≤d := by
    have lo := mul_le_mul la ls (by exact_mod_cast hsl) w.nonneg
    have hi := mul_le_mul ua us sp.le (w.nonneg.trans ua)
    have hd1 := norm_sub_norm_le (mean w.q) ((w.a*secondMoment w.q:ℝ):ℂ)
    have hd2 := norm_sub_norm_le ((w.a*secondMoment w.q:ℝ):ℂ) (mean w.q)
    rw [norm_sub_rev] at hd2
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg w.nonneg sp.le)] at hd1 hd2
    unfold displacement
    push_cast
    exact max_le (norm_nonneg _) (max_le (by dsimp [d]; linarith) (by dsimp [d]; linarith))
  unfold basic
  split_ifs with hpos
  · have vr : 0<(V:ℝ) := by exact_mod_cast hpos
    have bound := reciprocal_radial_variance_lower hm w.a w.critical w.centered hn vr hV
    change (m:ℝ)*d^2/V≤scatter w.q at bound
    have d0 : (0:ℝ)≤(displacement b:ℝ) := by exact_mod_cast (le_max_left _ _ : 0≤displacement b)
    have d1 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0 hd 2)
      (Nat.cast_nonneg m)) vr.le).trans bound
    have d2 := div_le_div_of_nonneg_right d1 (by linarith : 0≤2*secondMoment w.q)
    have ss : 0<2*(b.sh:ℝ) := by linarith
    push_cast
    calc
      _ = ((m:ℝ)*(displacement b:ℝ)^2/V)/(2*(b.sh:ℝ)) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by linarith : 0<2*secondMoment w.q)
          (by linarith : 2*secondMoment w.q≤2*(b.sh:ℝ))).trans d2
  · simp only [Rat.cast_zero]
    exact div_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (by positivity)

private theorem defect_atom {x B : ℝ} (hx : 0<x) (hx1 : x≤1) (hB : 0≤B) (hBx : B≤x) :
    (x⁻¹-x-(1-x^2))*(B*(1+B))≤(1-x^2)^2 := by
  have hpos : 0≤x⁻¹-x-(1-x^2) := by
    have e : x⁻¹-x-(1-x^2) = (1-x)^2*(1+x)/x := by field_simp; ring
    rw [e]; positivity
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hBx (by linarith : 1+B≤1+x)
    (by linarith) hx.le) hpos
  apply h.trans_eq
  field_simp; ring

theorem defect_sum {m : ℕ} (hm : 0<m) (w : Configuration m) :
    (m:ℝ)*(w.a-‖mean w.q‖) ≤ ∑j, (‖w.q j‖⁻¹-‖w.q j‖) := by
  have hq (j : Fin m) : w.q j≠0 :=
    reciprocal_ne_zero w.a w.critical (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j))) j
  have hu j : ‖w.q j‖≤1 := (reciprocal_norm_lt_one w.a w.critical w.far j).le
  have ss : (∑j, (w.q j)⁻¹) = (m:ℂ)*(w.a:ℂ) := by
    simp [Configuration.q,reciprocalFamily,Finset.sum_sub_distrib,w.centered]
  have cc : (∑j, conj (w.q j)) = conj ((m:ℂ)*mean w.q) := by
    rw [← sum_eq_card_mul_mean hm w.q,map_sum]
  have h := norm_sub_norm_le (∑j,(w.q j)⁻¹) (∑j,conj (w.q j))
  rw [← Finset.sum_sub_distrib] at h
  have hb := h.trans (norm_sum_le _ _)
  simp only [ss,cc,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg w.nonneg,
    Complex.norm_conj,inverse_conjugate_norm (hq _) (hu _)] at hb
  linarith only [hb]

theorem near_scatter {m : ℕ} (hm : 0<m) (w : Configuration m) {l r h B : ℝ}
    (hl : l≤w.a) (hr : ‖mean w.q‖≤r) (hh : h≤secondMoment w.q)
    (hB : 0≤B) (ht : B^2≤1-(m:ℝ)*(1-h)) :
    (m:ℝ)*max 0 (max 0 (l-r-(1-h))*B*(1+B)-(1-h)^2)≤scatter w.q := by
  let u := fun j => ‖w.q j‖^2
  let d := fun j => 1-u j
  let s := secondMoment w.q
  let F := 1-h
  have m0 : 0≤(m:ℝ) := by positivity
  have qpos (j : Fin m) : 0<‖w.q j‖ := norm_pos_iff.mpr <| reciprocal_ne_zero w.a w.critical
    (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j))) j
  have q1 (j : Fin m) : ‖w.q j‖≤1 := (reciprocal_norm_lt_one w.a w.critical w.far j).le
  have d0 (j : Fin m) : 0≤d j := by dsimp [d,u]; nlinarith [q1 j,qpos j]
  have s1 : s≤1 := (secondMoment_reciprocal_lt_one hm w.a w.critical w.far).le
  have ds : ∑j, d j = (m:ℝ)*(1-s) := reciprocal_weight_sum hm w.a w.critical
  have dsum := ds.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) m0)
  have low (j : Fin m) : B≤‖w.q j‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _)
    have h := (Finset.single_le_sum (fun j _ => d0 j) (Finset.mem_univ j)).trans dsum
    change 1-‖w.q j‖^2≤_ at h
    linarith
  have atom j := defect_atom (qpos j) (q1 j) hB (low j)
  have up := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => atom j)
  change (∑j, (‖w.q j‖⁻¹-‖w.q j‖-d j)*(B*(1+B))) ≤ ∑j, (d j)^2 at up
  rw [← Finset.sum_mul,Finset.sum_sub_distrib] at up
  have shift := defect_sum hm w
  have dist : (m:ℝ)*(l-r-F) ≤ (∑j, (‖w.q j‖⁻¹-‖w.q j‖)) - ∑j,d j := by
    dsimp [F]
    linarith only [shift,dsum,mul_le_mul_of_nonneg_left (sub_le_sub hl hr) m0]
  have d2 : (m:ℝ)*(max 0 (l-r-F)*B*(1+B)) ≤ ∑j, (d j)^2 := by
    rcases le_total 0 (l-r-F) with hv|hv
    · rw [max_eq_right hv]
      have prod := (mul_le_mul_of_nonneg_right dist (mul_nonneg hB (by linarith : 0≤1+B))).trans up
      linarith only [prod]
    · rw [max_eq_left hv,zero_mul,zero_mul,mul_zero]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have zeroSum : ∑j,(u j-s)=0 := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_eq_zero.mpr (sum_sq_eq_card_mul_secondMoment hm w.q)
  have atom' (j) : (u j-s)^2=(d j)^2-(1-s)^2+2*(1-s)*(u j-s) := by dsimp [d]; ring
  have diff : scatter w.q = (∑ j,(d j)^2)-(m:ℝ)*(1-s)^2 := by
    change ∑j,(u j-s)^2=_
    simp only [atom',Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,zeroSum,
      mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have upper := pow_le_pow_left₀ (sub_nonneg.mpr s1) (sub_le_sub_left hh 1) 2
  rw [mul_max_of_nonneg _ _ m0,mul_zero]
  apply max_le (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  change _≤scatter w.q
  rw [diff]
  dsimp [F] at d2
  linarith only [d2,mul_le_mul_of_nonneg_left upper m0]

def enhanced (m : ℕ) (b : Box) : ℚ :=
  let df := 1-b.sl
  let tm := 1-(m:ℚ)*df
  let v := QuadraticTangZhang.roundedSqrtLower (2^40) tm
  if 0<tm then (m:ℚ)/2*max 0 (max 0 (b.al-b.rh-df)*v*(1+v)-df^2) else 0

theorem enhanced_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Box)
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) :
    (enhanced m b:ℝ)≤scatter w.q/(2*secondMoment w.q) := by
  have hne j : (w.a:ℂ)-w.critical j≠0 := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
  have sp : 0<secondMoment w.q := secondMoment_reciprocal_pos hm w.a w.critical hne
  have s1 : secondMoment w.q≤1 := (secondMoment_reciprocal_lt_one hm w.a w.critical w.far).le
  have sc : 0≤scatter w.q := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  obtain ⟨la,_,_,ur,ls,_⟩ := hb
  dsimp only [enhanced]
  split_ifs with hpos
  · let t := 1-(m:ℚ)*(1-b.sl)
    let v := QuadraticTangZhang.roundedSqrtLower (2^40) t
    have hv0 : 0≤v := QuadraticTangZhang.roundedSqrtLower_nonneg _ _
    have hv := QuadraticTangZhang.roundedSqrtLower_sq (by decide : 0<2^40) hpos.le
    have hv' : (v:ℝ)^2≤1-(m:ℝ)*(1-(b.sl:ℝ)) := by exact_mod_cast hv
    have near := near_scatter hm w la ur ls (by exact_mod_cast hv0 : 0≤(v:ℝ)) hv'
    have div := div_le_div_of_nonneg_right near (by norm_num : (0:ℝ)≤2)
    have small := div_le_div_of_nonneg_left sc (by linarith : 0<2*secondMoment w.q)
      (by linarith : 2*secondMoment w.q≤2)
    apply le_trans _ small
    push_cast
    change (m:ℝ)/2*max 0 (max 0 _*(v:ℝ)*(1+(v:ℝ))-_ )≤_
    linarith only [div]
  · simp only [Rat.cast_zero]
    exact div_nonneg sc (by positivity)

def loss (m : ℕ) (b : Box) (V : ℚ) := max (basic m b V) (enhanced m b)

theorem sound {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Box) {V : ℚ}
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (hV : secondMoment w.critical≤(V:ℝ))
    (hal : 0≤b.al) (hsl : 0≤b.sl) : (loss m b V:ℝ) ≤ (m:ℝ)*Real.log b.sh +
      2*∑ j,Real.log ‖(w.a:ℂ)-w.critical j‖ := by
  rw [loss,Rat.cast_max]
  exact (max_le (basic_sound hm w b hb hV hal hsl) (enhanced_sound hm w b hb)).trans
    (log_loss hm w hb.2.2.2.2.2)

end Borcea.LowDegreeCover.ReciprocalLoss
