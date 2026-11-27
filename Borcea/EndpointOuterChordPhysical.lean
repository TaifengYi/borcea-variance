import Borcea.EndpointMediumChordFactors
import Borcea.EndpointVariableRadiusFloor
import Borcea.EndpointMiddleDrift300
import Borcea.EndpointOuterChordCover
import Borcea.EndpointOuterChordPanel
import Borcea.EndpointOuterChordIntegral

namespace Borcea
open BorceaVariance Set MeasureTheory OuterChord

private theorem chord_root_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : OuterChord.Box) (ok : Admissible b) {r : ℝ} (af : b.radius.Contains a)
    (rf : b.ratio.Contains r) (ratio : ∑ j,(reciprocalFamily a ζ j).re =
      r*a*(∑ j,‖reciprocalFamily a ζ j‖^2)) :
    (b.root:ℝ) ≤ Real.sqrt (∑ j,‖reciprocalFamily a ζ j‖^2) := by
  obtain ⟨l1,_,r0,_,rootP,g1,geo,price⟩ := ok
  have al : 1<(b.radius.lo:ℝ) := by exact_mod_cast l1
  have γ : 1≤(b.gamma:ℝ) := by exact_mod_cast g1
  have gp : 0≤(b.gamma:ℝ) := by linarith only [γ]
  have ap : 1<a := al.trans_le af.1
  have hi : 1<(b.radius.hi:ℝ) := ap.trans_le af.2
  have rp : 0≤r := (show 0≤(b.ratio.lo:ℝ) by exact_mod_cast r0).trans rf.1
  have geom := (Rat.cast_le (K:=ℝ)).mpr geo
  push_cast at geom
  have wave : a+1≤(b.gamma:ℝ)*a*(a-1) := calc
    _ ≤ (b.radius.hi:ℝ)+1 := by linarith only [af.2]
    _ ≤ _ := geom
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left af.1 gp) (sub_le_sub_right af.1 1)
      (by linarith only [al]) (mul_nonneg gp (by linarith only [ap]))
  let W := ∑ j,‖reciprocalFamily a ζ j‖^2
  have wn : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let A : ℝ := b.radius.hi
  let G : ℝ := b.gamma
  let H : ℝ := b.ratio.hi
  let C := A+((G+1)*A-1)*H*A
  have co : 0≤(G+1)*a-1 := by
    dsimp only [G]; nlinarith only [ap.le,γ,mul_nonneg gp (by linarith only [ap] : 0≤a)]
  have cu : (G+1)*a-1≤(G+1)*A-1 := sub_le_sub_right (mul_le_mul_of_nonneg_left af.2 (by dsimp only [G];linarith only [γ])) _
  have prod := mul_le_mul (mul_le_mul cu rf.2 rp (co.trans cu)) af.2
    (by linarith only [ap]) (mul_nonneg (co.trans cu) (rp.trans rf.2))
  have cp : 0<C := by
    dsimp only [C]; linarith only [hi,mul_nonneg (mul_nonneg (co.trans cu) (rp.trans rf.2)) (by linarith only [hi] : 0≤A)]
  have floor := v.variable_radius_floor (by omega) ζ hζ ap γ wave
  change (m:ℝ)≤a*W+((G+1)*a-1)*(∑j,(reciprocalFamily a ζ j).re) at floor
  rw [ratio] at floor
  change (m:ℝ)≤a*W+((G+1)*a-1)*(r*a*W) at floor
  have mcap : (m:ℝ)≤W*C := by
    dsimp only [C]
    nlinarith only [floor,mul_le_mul_of_nonneg_left (add_le_add af.2 prod) wn]
  have cut := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at cut
  change (b.root:ℝ)^2*C≤299 at cut
  have rootSquare : (b.root:ℝ)^2≤W := (mul_le_mul_iff_left₀ cp).mp
    (cut.trans ((show (299:ℝ)≤m by exact_mod_cast hm).trans mcap))
  exact (Real.le_sqrt (Rat.cast_pos.mpr rootP).le wn).mpr rootSquare

/-- The middle positive-ratio branch on the outer annulus from degree 300 to 401. -/
theorem EndpointViolation.medium_outer_chord_from300 {m : ℕ} (hm : 299≤m) (hmU : m≤400)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 53/40≤a) (hA : a≤9/4)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑ j, ‖q j‖^2
  let R := ∑ j, (q j).re
  let X := Real.sqrt W
  let B := a*X
  let r := R/(a*W)
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have ap := v.radius_pos
  obtain ⟨wm,floor,_,_,_,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at wm
  change (m:ℝ)≤(1+a)^2*W at floor
  have wp := pos_of_mul_pos_right (mp.trans_le floor) (sq_nonneg (1+a))
  have xp : 0<X := Real.sqrt_pos.mpr wp
  have sqX : X^2=W := Real.sq_sqrt wp.le
  have aw := mul_pos ap wp
  have mw : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  have mr : R=(m:ℝ)*(mean q).re := by change R=(m:ℝ)*(R/(m:ℝ));field_simp
  have lo : 1/6≤r := (le_div_iff₀ aw).mpr (by
    rw [mw,mr]; nlinarith only [mul_le_mul_of_nonneg_left hlo mp.le])
  have hi : r≤7/20 := (div_le_iff₀ aw).mpr (by
    rw [mw,mr]; nlinarith only [mul_le_mul_of_nonneg_left hhi mp.le])
  have ratio : R=r*a*W := by dsimp only [r];field_simp
  obtain ⟨b,N,af,rf,ok,npos,cost⟩ := OuterChord.covered a r
    (by simpa using ha) (by simpa using hA) (by simpa using lo) (by simpa using hi)
  have xlo := chord_root_floor hm v ζ hζ b ok af rf ratio
  have cap : B≤46 := by
    have xcap : X≤20 := (Real.sqrt_le_left (by norm_num)).mpr
      (by norm_num;exact wm.trans (by exact_mod_cast hmU))
    dsimp only [B]
    linarith only [mul_le_mul hA xcap xp.le (by norm_num)]
  let F (t : ℝ) := a^2*directMajorant q a t
  have cont : Continuous F := by unfold F directMajorant; fun_prop
  have qn (j : Fin m) : ‖q j‖≤1 := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    have d := v.outside _ (Polynomial.isRoot_of_mem_roots mem)
    rw [v.mark_eq,dist_eq_norm] at d
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ d.le)
  have upper := OuterChord.integral_bound b N npos cost F cont (mul_pos ap xp) cap (by
    intro j _ t ht left right
    let u := a*t
    let x := u*X
    let D := directMajorant q a t
    have idx : B*t=x := by dsimp only [B,x,u];ring
    have eqD : directMajorant q u 1=D := by simp [D,u,directMajorant,Complex.ofReal_mul]
    obtain ⟨first,second⟩ := medium_chord_factors q qn ap.le ht.1 ht.2 (by linarith only [lo] : 0≤r)
      (v.segment_factor_budget hm0 ζ hζ ap.le le_rfl) ratio
    change directMajorant q u 1≤W*((33/20)*Real.exp (-u*R+u^2*W/2)) at first
    change directMajorant q u 1≤W*((9/2)*Real.exp (-(1/2-r)*u^2*W/(1+u)-u*R*(1-t)/(1+u)^2)) at second
    have e1 : -u*R+u^2*W/2= -(r*a*X)*x+x^2/2 := by dsimp only [x];rw [ratio,←sqX];ring
    have e2 : -(1/2-r)*u^2*W/(1+u)-u*R*(1-t)/(1+u)^2 =
        -((1/2-r)*x^2/(1+u))-(r*a*X)*x*(1-t)/(1+u)^2 := by
      dsimp only [x];rw [ratio,←sqX];ring
    rw [eqD,e1] at first
    rw [eqD,e2] at second
    have p := OuterChord.panel_upper b ok (node N j) (node N (j+1))
      (X:=X) (x:=x) (u:=u) (t:=t) (F:=D/W) af rf xlo
      (by dsimp only [node];split_ifs <;> push_cast <;> positivity) (idx ▸ left) (idx ▸ right)
      ht.1 ht.2 rfl rfl ((div_le_iff₀ wp).mpr (first.trans_eq (mul_comm _ _)))
      ((div_le_iff₀ wp).mpr (second.trans_eq (mul_comm _ _)))
    have d := (div_le_iff₀ wp).mp p
    change a^2*D≤B^2*_
    dsimp only [B];rw [mul_pow,sqX]
    nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg a)])
  have lift : (fun t:ℝ=>t*F t) = (fun t:ℝ=>a^2*(t*directMajorant q a t)) := by funext t;dsimp [F];ring
  rw [lift,intervalIntegral.integral_const_mul] at upper
  exact (v.middle_integral_floor_from300 hm (by linarith only [ha]) (by linarith only [hA]) ζ hζ).not_gt upper

end Borcea

#print axioms Borcea.EndpointViolation.medium_outer_chord_from300
