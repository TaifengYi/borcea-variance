import Borcea.EndpointMediumRows
import Borcea.EndpointMediumPanelSound
import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointMiddleGaussian

namespace Borcea.MediumShape
open BorceaVariance FiniteCells

/-- Normalize the real first moment and the imaginary part of the second moment. -/
theorem physical_ray {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hA : a≤9/4) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    let W := (m:ℝ)*s
    ∃ ρ j : ℝ, Ray q a W ρ j ∧ 0<s ∧ s≤1 ∧ 0≤j ∧ j≤1 ∧
      j≤2*(1+a)*ρ ∧ (mean q).re=ρ*a*s ∧ ‖mean q‖^2≤2*ρ*s := by
  intro q s W
  let T := ∑k,q k
  let R := ∑k,(q k).re
  let J := ∑k,(q k).im^2
  let ρ := R/(a*W)
  let j := J/W
  have ha := v.radius_pos
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have hW : ∑k,‖q k‖^2=W := sum_sq_eq_card_mul_secondMoment hm q
  obtain ⟨ws,mw,_,ang,cq,_,hM⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  change (∑k,‖q k‖^2)≤(m:ℝ) at ws
  change (m:ℝ)≤(1+a)^2*(∑k,‖q k‖^2) at mw
  rw [hW] at ws mw
  have wp : 0<W := by by_contra! bad;nlinarith only [mw,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+a)) bad,mp]
  have sp : 0<s := pos_of_mul_pos_right wp mp.le
  have s1 : s≤1 := (mul_le_mul_iff_right₀ mp).mp (by simpa only [mul_one] using ws)
  have hj : j*W=J := div_mul_cancel₀ _ wp.ne'
  have hρ : ρ*a*W=R := by rw [mul_assoc,div_mul_cancel₀ _ (mul_pos ha wp).ne']
  have hq k : ‖q k‖≤1 := by
    have hz : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ k)⁻¹‖≤1;rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hz)).le)
  have hmre : (mean q).re=R/(m:ℝ) := by rfl
  change a*J≤2*(1+a)*T.re at ang
  have hr : T.re=R := Complex.re_sum _ _
  rw [hr,←hρ,←hj] at ang
  change (∑k,q k^2).re=(∑k,‖q k‖^2)-2*J at cq
  rw [hW,←hj] at cq
  have hJ1 : J≤W := by
    rw [←hW];apply Finset.sum_le_sum;intro k _
    rw [Complex.sq_norm,Complex.normSq_apply];nlinarith only [sq_nonneg (q k).re]
  have hMM : ‖mean q‖=‖T‖/(m:ℝ) := by
    have he := congrArg norm (sum_eq_card_mul_mean hm q)
    change ‖T‖=‖(m:ℂ)*mean q‖ at he
    rw [norm_mul,Complex.norm_natCast] at he
    rw [eq_div_iff mp.ne'];linarith only [he]
  change a*‖T‖^2≤2*(m:ℝ)*T.re at hM
  rw [hr,←hρ] at hM
  refine ⟨ρ,j,⟨ha.le,hA,hq,v.segment_factor_budget hm ζ hζ ha.le le_rfl,hW,hρ.symm,hj.symm,cq⟩,
    sp,s1,div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) wp.le,(div_le_one wp).mpr hJ1,?_,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ (mul_pos ha wp)).mp;nlinarith only [ang]
  · rw [hmre,div_eq_iff mp.ne',←hρ];dsimp only [W];ring
  · rw [hMM,div_pow,div_le_iff₀ (sq_pos_of_pos mp)]
    apply (mul_le_mul_iff_right₀ ha).mp
    dsimp only [W] at hM;nlinarith only [hM]

theorem frame_floors {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ)) (hρ : (mean (reciprocalFamily a ζ)).re=ρ*a*s)
    (hj : j≤2*(1+a)*ρ) (b : Box) (hb : b.Contains a s ρ m j) (u : ℚ)
    (hP : (0:ℝ)≤b.ratio.hi) :
    (secondFloor b u:ℝ)≤s ∧ j≤(angularCeiling b:ℝ) := by
  have ha := v.radius_pos
  have hA := ha.le.trans hb.radius.2
  have hs0 : 0≤s := by rw [hs];exact QuadraticTangZhang.secondMoment_nonneg _
  have sf : 1/(1+a)^2≤s := by
    have hh := v.floor;rw [←hζ,v.mark_eq] at hh
    simpa [hs,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using hh
  constructor
  · unfold secondFloor;rw [Rat.cast_max,Rat.cast_max]
    refine max_le hb.second.1 (max_le ?_ ?_)
    · push_cast
      exact (one_div_le_one_div_of_le (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) (add_le_add_right hb.radius.2 1) 2)).trans sf
    · split_ifs with H
      · obtain ⟨u0,u1,Au,cond⟩ := H
        push_cast
        rw [hs]
        apply v.ratio_second_moment_floor hm ζ hζ hb.radius.2 hP (by exact_mod_cast u0) (by exact_mod_cast u1)
          (by exact_mod_cast Au) (by exact_mod_cast cond)
        rw [←hs,hρ]
        nlinarith only [mul_le_mul_of_nonneg_right hb.ratio.2 (mul_nonneg ha.le hs0)]
      · simpa only [Rat.cast_zero] using hs0
  · unfold angularCeiling;push_cast;refine le_min hb.angle.2 (hj.trans ?_)
    have h₁ := mul_le_mul_of_nonneg_left hb.ratio.2 (show 0≤1+a by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (add_le_add_right hb.radius.2 1) hP
    nlinarith only [h₁,h₂]

theorem frame_encloses {a s ρ m j : ℝ} (b : Box) (u : ℚ) (hb : b.Contains a s ρ m j)
    (ha : (0:ℝ)≤b.radius.lo) (hm : (0:ℝ)≤b.degree.lo) (hs : 0≤s) (hj : 0≤j)
    (floors : (secondFloor b u:ℝ)≤s ∧ j≤(angularCeiling b:ℝ)) :
    (b.frame u).Encloses a (a^2*(m*s)) ρ j := by
  have hsf : (0:ℝ)≤secondFloor b u := by
    unfold secondFloor;rw [Rat.cast_max,Rat.cast_max]
    exact (show (0:ℝ)≤((1/(1+b.radius.hi)^2:ℚ):ℝ) by push_cast;positivity).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hr := ha.trans hb.radius.1
  have hmr := hm.trans hb.degree.1
  refine ⟨hb.radius.2,?_,?_,?_,hb.ratio.1,hb.ratio.2,hb.angle.1,floors.2,hj⟩
  · dsimp [Box.frame];push_cast
    nlinarith only [mul_le_mul (mul_le_mul hb.degree.1 (pow_le_pow_left₀ ha hb.radius.1 2) (sq_nonneg _) hmr) floors.1 hsf (mul_nonneg hmr (sq_nonneg a))]
  · dsimp [Box.frame];push_cast
    nlinarith only [mul_le_mul (mul_le_mul hb.degree.2 (pow_le_pow_left₀ hr hb.radius.2 2) (sq_nonneg _) (hmr.trans hb.degree.2))
      hb.second.2 hs (mul_nonneg (hmr.trans hb.degree.2) (sq_nonneg _))]
  · dsimp [Box.frame];push_cast;positivity

end Borcea.MediumShape
