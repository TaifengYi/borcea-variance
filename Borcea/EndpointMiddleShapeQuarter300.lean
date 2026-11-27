import Borcea.EndpointMiddleShapeTerminal300

namespace Borcea.EndpointShape
open BorceaVariance

/-- A support-plane cover for the quarter preceding the terminal half of the segment. -/
private def Covered (A B l h : ℚ) : Prop :=
  ∀ a t : ℝ, (A:ℝ)≤a → a≤B → (l:ℝ)≤t → t≤h →
    ∃ (G : ℕ) (B' l' h' b β : ℚ), 0<G ∧ Accepted G B' l' h' b β ∧
      a≤B' ∧ (0:ℝ)≤l' ∧ (l':ℝ)≤t ∧ t≤h' ∧ (h':ℝ)≤1 ∧
      (b:ℝ)+(β:ℝ)/a≤ -(1/30) ∧ (β:ℝ)/a≤1/2

private theorem ofPlane {A B l h b β : ℚ} {G : ℕ}
    (hc : 0<G ∧ 0<A ∧ 0≤l ∧ h≤1 ∧ Accepted G B l h b β ∧
      b+β/A≤ -(1/30) ∧ β/A≤1/2) : Covered A B l h := by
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

private theorem row0 : Covered (9/4) (591/256) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(541/1000)) (by decide +kernel)

private theorem row1 : Covered (591/256) (303/128) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(551/1000)) (by decide +kernel)

private theorem row2 : Covered (9/4) (303/128) (17/64) (9/32) :=
  ofPlane (G:=64) (b:=(-59/200)) (β:=(291/500)) (by decide +kernel)

private theorem row3 : Covered (303/128) (621/256) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(141/250)) (by decide +kernel)

private theorem row4 : Covered (621/256) (159/64) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(23/40)) (by decide +kernel)

private theorem row5 : Covered (303/128) (159/64) (17/64) (9/32) :=
  ofPlane (G:=64) (b:=(-184/625)) (β:=(303/500)) (by decide +kernel)

private theorem row6 : Covered (9/4) (303/128) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-3153/10000)) (β:=(629/1000)) (by decide +kernel)

private theorem row7 : Covered (303/128) (159/64) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-3153/10000)) (β:=(131/200)) (by decide +kernel)

private theorem row8 : Covered (159/64) (333/128) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(149/250)) (by decide +kernel)

private theorem row9 : Covered (159/64) (333/128) (17/64) (9/32) :=
  ofPlane (G:=64) (b:=(-59/200)) (β:=(629/1000)) (by decide +kernel)

private theorem row10 : Covered (333/128) (87/32) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-687/2500)) (β:=(77/125)) (by decide +kernel)

private theorem row11 : Covered (333/128) (87/32) (17/64) (9/32) :=
  ofPlane (G:=64) (b:=(-59/200)) (β:=(13/20)) (by decide +kernel)

private theorem row12 : Covered (159/64) (333/128) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-3149/10000)) (β:=(679/1000)) (by decide +kernel)

private theorem row13 : Covered (333/128) (87/32) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-63/200)) (β:=(701/1000)) (by decide +kernel)

private theorem row14 : Covered (9/4) (159/64) (5/16) (11/32) :=
  ofPlane (G:=64) (b:=(-891/2500)) (β:=(717/1000)) (by decide +kernel)

private theorem row15 : Covered (9/4) (159/64) (11/32) (3/8) :=
  ofPlane (G:=32) (b:=(-3861/10000)) (β:=(787/1000)) (by decide +kernel)

private theorem row16 : Covered (159/64) (87/32) (5/16) (3/8) :=
  ofPlane (G:=64) (b:=(-891/2500)) (β:=(801/1000)) (by decide +kernel)

private theorem row17 : Covered (87/32) (363/128) (1/4) (17/64) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(639/1000)) (by decide +kernel)

private theorem row18 : Covered (87/32) (363/128) (17/64) (9/32) :=
  ofPlane (G:=32) (b:=(-2851/10000)) (β:=(337/500)) (by decide +kernel)

private theorem row19 : Covered (363/128) (189/64) (1/4) (9/32) :=
  ofPlane (G:=64) (b:=(-2749/10000)) (β:=(679/1000)) (by decide +kernel)

private theorem row20 : Covered (87/32) (189/64) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-3153/10000)) (β:=(749/1000)) (by decide +kernel)

private theorem row21 : Covered (189/64) (393/128) (1/4) (9/32) :=
  ofPlane (G:=64) (b:=(-687/2500)) (β:=(699/1000)) (by decide +kernel)

private theorem row22 : Covered (393/128) (51/16) (1/4) (9/32) :=
  ofPlane (G:=64) (b:=(-2747/10000)) (β:=(723/1000)) (by decide +kernel)

private theorem row23 : Covered (189/64) (51/16) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-787/2500)) (β:=(199/250)) (by decide +kernel)

private theorem row24 : Covered (87/32) (189/64) (5/16) (3/8) :=
  ofPlane (G:=64) (b:=(-891/2500)) (β:=(853/1000)) (by decide +kernel)

private theorem row25 : Covered (189/64) (51/16) (5/16) (3/8) :=
  ofPlane (G:=64) (b:=(-3569/10000)) (β:=(907/1000)) (by decide +kernel)

private theorem row26 : Covered (9/4) (159/64) (3/8) (7/16) :=
  ofPlane (G:=32) (b:=(-268/625)) (β:=(881/1000)) (by decide +kernel)

private theorem row27 : Covered (9/4) (159/64) (7/16) (1/2) :=
  ofPlane (G:=32) (b:=(-5219/10000)) (β:=(253/250)) (by decide +kernel)

private theorem row28 : Covered (159/64) (87/32) (3/8) (1/2) :=
  ofPlane (G:=64) (b:=(-557/1250)) (β:=(497/500)) (by decide +kernel)

private theorem row29 : Covered (87/32) (51/16) (3/8) (1/2) :=
  ofPlane (G:=64) (b:=(-1113/2500)) (β:=(557/500)) (by decide +kernel)

private theorem row30 : Covered (51/16) (219/64) (1/4) (9/32) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(761/1000)) (by decide +kernel)

private theorem row31 : Covered (219/64) (117/32) (1/4) (9/32) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(799/1000)) (by decide +kernel)

private theorem row32 : Covered (51/16) (117/32) (9/32) (5/16) :=
  ofPlane (G:=64) (b:=(-3153/10000)) (β:=(877/1000)) (by decide +kernel)

private theorem row33 : Covered (117/32) (33/8) (1/4) (9/32) :=
  ofPlane (G:=64) (b:=(-2749/10000)) (β:=(873/1000)) (by decide +kernel)

private theorem row34 : Covered (117/32) (33/8) (9/32) (5/16) :=
  ofPlane (G:=32) (b:=(-3043/10000)) (β:=(243/250)) (by decide +kernel)

private theorem row35 : Covered (51/16) (117/32) (5/16) (3/8) :=
  ofPlane (G:=64) (b:=(-1783/5000)) (β:=(997/1000)) (by decide +kernel)

private theorem row36 : Covered (117/32) (33/8) (5/16) (3/8) :=
  ofPlane (G:=32) (b:=(-689/2000)) (β:=(1101/1000)) (by decide +kernel)

private theorem row37 : Covered (51/16) (117/32) (3/8) (1/2) :=
  ofPlane (G:=32) (b:=(-4289/10000)) (β:=(311/250)) (by decide +kernel)

private theorem row38 : Covered (117/32) (33/8) (3/8) (1/2) :=
  ofPlane (G:=32) (b:=(-2147/5000)) (β:=(1351/1000)) (by decide +kernel)

private theorem row39 : Covered (33/8) (147/32) (1/4) (9/32) :=
  ofPlane (G:=32) (b:=(-1329/5000)) (β:=(953/1000)) (by decide +kernel)

private theorem row40 : Covered (33/8) (147/32) (9/32) (5/16) :=
  ofPlane (G:=32) (b:=(-609/2000)) (β:=(209/200)) (by decide +kernel)

private theorem row41 : Covered (147/32) (81/16) (1/4) (5/16) :=
  ofPlane (G:=64) (b:=(-172/625)) (β:=(107/100)) (by decide +kernel)

private theorem row42 : Covered (33/8) (81/16) (5/16) (3/8) :=
  ofPlane (G:=32) (b:=(-3443/10000)) (β:=(1271/1000)) (by decide +kernel)

private theorem row43 : Covered (81/16) 6 (1/4) (5/16) :=
  ofPlane (G:=64) (b:=(-11/40)) (β:=(1199/1000)) (by decide +kernel)

private theorem row44 : Covered (81/16) 6 (5/16) (3/8) :=
  ofPlane (G:=32) (b:=(-689/2000)) (β:=(141/100)) (by decide +kernel)

private theorem row45 : Covered (33/8) 6 (3/8) (1/2) :=
  ofPlane (G:=64) (b:=(-4451/10000)) (β:=(1677/1000)) (by decide +kernel)

private theorem quarterCover : Covered (9/4) 6 (1/4) (1/2) :=
  (splitRadius (splitRadius (splitTime (splitRadius (splitTime (splitRadius (splitTime (splitRadius (splitTime (splitRadius row0 row1) row2) (splitTime (splitRadius row3 row4) row5)) (splitRadius row6 row7)) (splitTime (splitRadius (splitTime row8 row9) (splitTime row10 row11)) (splitRadius row12 row13))) (splitRadius (splitTime row14 row15) row16)) (splitTime (splitRadius (splitTime (splitRadius (splitTime row17 row18) row19) row20) (splitTime (splitRadius row21 row22) row23)) (splitRadius row24 row25))) (splitRadius (splitRadius (splitTime row26 row27) row28) row29)) (splitTime (splitTime (splitRadius (splitTime (splitRadius row30 row31) row32) (splitTime row33 row34)) (splitRadius row35 row36)) (splitRadius row37 row38))) (splitTime (splitRadius (splitTime (splitRadius (splitTime row39 row40) row41) row42) (splitTime row43 row44)) row45))

/-- From degree 300, both products have exponential decay from time one quarter
to one, throughout the marked-radius interval from nine quarters to six. -/
theorem terminal_three_quarters_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) {t : ℝ} (ht : 1/4≤t) (hh : t≤1) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a t‖≤Real.exp (-(m:ℝ)/30) ∧
    directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp (-(m:ℝ)/32) := by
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
  · have H := terminal_half_from300 hm v ζ hζ ha hA hl hh
    refine ⟨H.1.trans (Real.exp_le_exp.mpr (by linarith only [hmR])),H.2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmR]))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

end Borcea.EndpointShape

