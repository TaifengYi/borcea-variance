import Borcea.EndpointMiddleGaussian
import Borcea.EndpointSmallMedianCentroid
import Mathlib.Algebra.Order.Chebyshev

namespace Borcea
open BorceaVariance

theorem reciprocal_positive_real (a : ℝ) (ha : 0 < a) (w : ℂ)
    (hne : (a:ℂ)-w ≠ 0) :
    a-‖w‖ ≤ a^2*max (((a:ℂ)-w)⁻¹).re 0 := by
  let q := ((a:ℂ)-w)⁻¹
  by_cases hw : a ≤ ‖w‖
  · exact (sub_nonpos.mpr hw).trans (mul_nonneg (sq_nonneg _) (le_max_right _ _))
  have hpos : 0 < Complex.normSq ((a:ℂ)-w) := Complex.normSq_pos.mpr hne
  have hns : Complex.normSq ((a:ℂ)-w) = a^2-2*a*w.re+‖w‖^2 := by
    rw [Complex.normSq_sub,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq]
    simp [Complex.mul_re,pow_two]; ring
  have hqre : q.re = (a-w.re)/Complex.normSq ((a:ℂ)-w) := by
    simp only [q,Complex.inv_re,Complex.sub_re,Complex.ofReal_re,div_eq_mul_inv]
  have hqr : 0 ≤ q.re := by
    rw [hqre]; exact div_nonneg (by linarith [Complex.re_le_norm w]) hpos.le
  have hrw : -‖w‖ ≤ w.re := by linarith [Complex.abs_re_le_norm w,neg_abs_le w.re]
  have h1 : 1 ≤ (a+‖w‖)*q.re := by
    rw [hqre,←mul_div_assoc,le_div_iff₀ hpos,hns]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hw)) (show 0≤‖w‖+w.re by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (le_of_not_ge hw))
  change a-‖w‖ ≤ a^2*max q.re 0
  nlinarith only [h2,mul_nonneg (sq_nonneg ‖w‖) hqr,
    mul_le_mul_of_nonneg_left (le_max_left q.re 0) (sq_nonneg a)]

private theorem reciprocal_positive_part (a : ℝ) (ha : 0 < a) (w : ℂ)
    (hne : (a:ℂ)-w ≠ 0) :
    2*(a-‖w‖) ≤ a^2*(‖((a:ℂ)-w)⁻¹‖+(((a:ℂ)-w)⁻¹).re) := by
  let q := ((a:ℂ)-w)⁻¹
  have h := reciprocal_positive_real a ha w hne
  change a-‖w‖ ≤ a^2*max q.re 0 at h
  have hmax : 2*max q.re 0≤‖q‖+q.re := by
    rcases le_total 0 q.re with h0|h0
    · rw [max_eq_left h0]; linarith only [Complex.re_le_norm q]
    · rw [max_eq_right h0]; linarith only [neg_abs_le q.re,Complex.abs_re_le_norm q]
  change 2*(a-‖w‖)≤a^2*(‖q‖+q.re)
  linarith only [h,mul_le_mul_of_nonneg_left hmax (sq_nonneg a)]

/-- A small real reciprocal mean forces a larger reciprocal second moment
at radii at least three, by first-moment majorization of critical points. -/
theorem physical_floor_of_scalars {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {d c K : ℝ} (hc : 0≤c) (hK : 0≤K)
    (hcoef : (c+d)*a^2 ≤ 2*(a-1)) (hscale : 1 ≤ K*c^2)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ d) :
    (m:ℝ) ≤ K*(∑ j, ‖reciprocalFamily a ζ j‖^2) := by
  let q := reciprocalFamily a ζ
  let U := ∑ j,‖q j‖
  let R := ∑ j,(q j).re
  let W := ∑ j,‖q j‖^2
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hnorm := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at hnorm
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def,div_le_one hmR] at hnorm
  have hpoint j := reciprocal_positive_part a v.radius_pos (ζ j) (by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have he := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at he
    exact norm_pos_iff.mp (zero_lt_one.trans he))
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpoint j)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  change 2*((m:ℝ)*a-∑j,‖ζ j‖) ≤ a^2*(U+R) at hu
  change R/(m:ℝ)≤d at hd
  have hR := (div_le_iff₀ hmR).mp hd
  have hU : c*(m:ℝ) ≤ U := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos v.radius_pos)).mp
    nlinarith only [hu,hnorm,mul_le_mul_of_nonneg_right hcoef hmR.le,
      mul_le_mul_of_nonneg_left hR (sq_nonneg a)]
  have hsum := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => ‖q j‖)
  change U^2 ≤ ((Finset.univ : Finset (Fin m)).card:ℝ)*W at hsum
  simp only [Finset.card_univ,Fintype.card_fin] at hsum
  apply (mul_le_mul_iff_right₀ hmR).mp
  have hh := (pow_le_pow_left₀ (mul_nonneg hc hmR.le) hU 2).trans hsum
  nlinarith only [mul_le_mul_of_nonneg_left hh hK,mul_le_mul_of_nonneg_right hscale (sq_nonneg (m:ℝ))]

/-- A small real reciprocal mean forces a larger reciprocal second moment
at radii at least three, by first-moment majorization of critical points. -/
theorem EndpointViolation.compact_large_reciprocal_floor {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 3 ≤ a) (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/6000) :
    (m:ℝ) ≤ 16*(∑ j, ‖reciprocalFamily a ζ j‖^2) := by
  apply physical_floor_of_scalars hm v ζ hζ (c:=1/4) (by norm_num) (by norm_num) _ (by norm_num) hd
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha6),ha6,ha]

theorem compact_physical_moment_cell {a l u m W J X N K D C : ℝ} (hD : 0<D) (hC : 0≤C) (hlo : l≤a) (hhi : a≤u)
    (hl : 0<l) (hw : 0≤W) (hm : 0≤m) (hj : 0≤J) (hx : 0≤X) (hn : 0≤N)
    (hk : m≤K*W) (hd : D*X≤m) (hJ : a*J≤2*(1+a)*X) (hM : a*N^2≤2*m*X)
    (cJ : 2*(1+u)*K≤D*l*(9/100)) (cM : 2*K^2 ≤ D*l*C^2) :
    J≤(9/100)*W ∧ N≤C*W := by
  have hu : 0≤u := hl.le.trans (hlo.trans hhi)
  constructor
  · apply (mul_le_mul_iff_right₀ (mul_pos hD hl)).mp
    have h := ((mul_le_mul_of_nonneg_right hlo hj).trans hJ).trans
      (mul_le_mul_of_nonneg_right (show 2*(1+a)≤2*(1+u) by linarith) hx)
    nlinarith only [mul_le_mul_of_nonneg_left h hD.le,
      mul_le_mul_of_nonneg_left (hd.trans hk) (by positivity : 0≤2*(1+u)),mul_le_mul_of_nonneg_right cJ hw]
  · apply (pow_le_pow_iff_left₀ hn (by positivity) (by decide : (2:ℕ)≠0)).mp
    apply (mul_le_mul_iff_right₀ (mul_pos hD hl)).mp
    nlinarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hlo (sq_nonneg N)).trans hM) hD.le,
      mul_le_mul_of_nonneg_left hd hm,pow_le_pow_left₀ hm hk 2,
      mul_le_mul_of_nonneg_right cM (sq_nonneg W)]

private theorem compact_strong_cell {a l u m W J X N K D : ℝ} (hD : 0<D) (hlo : l≤a) (hhi : a≤u)
    (hl : 0<l) (hw : 0≤W) (hm : 0≤m) (hj : 0≤J) (hx : 0≤X) (hn : 0≤N)
    (hk : m≤K*W) (hd : D*X≤m) (hJ : a*J≤2*(1+a)*X) (hM : a*N^2≤2*m*X)
    (cJ : 2*(1+u)*K≤D*l*(9/100)) (cM : 2*K^2 ≤ D*l*(207/1000)^2) :
    J≤(9/100)*W ∧ N≤(207/1000)*W :=
  compact_physical_moment_cell hD (by norm_num) hlo hhi hl hw hm hj hx hn hk hd hJ hM cJ cM

/-- At every degree the first-moment budget improves the angular and
linear Gaussian statistics on the compact annulus. -/
theorem EndpointViolation.compact_physical_moment_6000 {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/100 ≤ a) (ha6 : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/6000) :
    let q := reciprocalFamily a ζ
    let W := ∑ j, ‖q j‖^2
    (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (207/1000)*W ∧ (∑ j,q j).re ≤ (1/100)*W := by
  let q := reciprocalFamily a ζ
  let W := ∑ j, ‖q j‖^2
  let M := ∑ j,q j
  let J := ∑ j,(q j).im^2
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ : 0≤J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨_,hs,hx,hj,_,_,hn⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  change (m:ℝ) ≤ (1+a)^2*W at hs
  change 0≤M.re at hx
  change a*J ≤ 2*(1+a)*M.re at hj
  change a*‖M‖^2 ≤ 2*(m:ℝ)*M.re at hn
  have hμ := hd
  change (∑ j,(q j).re)/(m:ℝ) ≤ 1/6000 at hμ
  rw [← Complex.re_sum,div_le_iff₀ hmR] at hμ
  have hX : M.re ≤ (m:ℝ)/6000 := by change (∑ j,q j).re≤_; linarith only [hμ]
  have floor (u : ℝ) (hu : a≤u) : (m:ℝ) ≤ (1+u)^2*W :=
    hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [v.radius_pos]) (by linarith) 2) hW)
  have cells (l u : ℝ) (hl : 0<l) (hla : l≤a) (hau : a≤u)
      (cj : 2*(1+u)*(1+u)^2≤6000*l*(9/100)) (cm : ((1+u)^2)^2≤3000*l*(207/1000)^2) :
      J≤9/100*W ∧ ‖M‖≤207/1000*W :=
    compact_strong_cell (D:=6000) (by norm_num) hla hau hl hW hmR.le hJ hx (norm_nonneg _)
      (floor u hau) (by linarith only [hX]) hj hn cj (by linarith only [cm])
  have hstats : J≤9/100*W ∧ ‖M‖≤207/1000*W := by
    by_cases h1 : a≤1/20
    · exact cells _ _ (by norm_num) ha h1 (by norm_num) (by norm_num)
    by_cases h2 : a≤2/5
    · exact cells _ _ (by norm_num) (le_of_not_ge h1) h2 (by norm_num) (by norm_num)
    by_cases h3 : a≤3/2
    · exact cells _ _ (by norm_num) (le_of_not_ge h2) h3 (by norm_num) (by norm_num)
    by_cases h4 : a≤5/2
    · exact cells _ _ (by norm_num) (le_of_not_ge h3) h4 (by norm_num) (by norm_num)
    by_cases h5 : a≤3
    · exact cells _ _ (by norm_num) (le_of_not_ge h4) h5 (by norm_num) (by norm_num)
    have h16 := v.compact_large_reciprocal_floor hm (le_of_not_ge h5) ha6 ζ hζ hd
    exact compact_strong_cell (D:=6000) (by norm_num) (le_of_not_ge h5) ha6 (by norm_num) hW hmR.le hJ hx (norm_nonneg _)
      h16 (by linarith only [hX]) hj hn (by norm_num) (by norm_num)
  exact ⟨hstats.1,hstats.2,by change M.re≤_; linarith only [floor 6 ha6,hX,hW]⟩

/-- At every degree the first-moment budget improves the angular and
linear Gaussian statistics on the compact annulus. -/
theorem EndpointViolation.compact_physical_moment_2500 {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/100 ≤ a) (ha6 : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re ≤ 1/2500) :
    let q := reciprocalFamily a ζ
    let W := ∑ j, ‖q j‖^2
    (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (207/1000)*W ∧ (∑ j,q j).re ≤ (1/100)*W := by
  let q := reciprocalFamily a ζ
  let W := ∑ j, ‖q j‖^2
  let M := ∑ j,q j
  let J := ∑ j,(q j).im^2
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ : 0≤J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmR : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  obtain ⟨_,hs,hx,hj,_,_,hn⟩ := v.gaussian_reciprocal_moments (by omega) ζ hζ
  change (m:ℝ) ≤ (1+a)^2*W at hs
  change 0≤M.re at hx
  change a*J ≤ 2*(1+a)*M.re at hj
  change a*‖M‖^2 ≤ 2*(m:ℝ)*M.re at hn
  have hμ := hd
  change (∑ j,(q j).re)/(m:ℝ) ≤ 1/2500 at hμ
  rw [← Complex.re_sum,div_le_iff₀ hmR] at hμ
  have hX : M.re ≤ (m:ℝ)/2500 := by change (∑ j,q j).re≤_; linarith only [hμ]
  have floor (u : ℝ) (hu : a≤u) : (m:ℝ) ≤ (1+u)^2*W :=
    hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [v.radius_pos]) (by linarith) 2) hW)
  have cells (l u : ℝ) (hl : 0<l) (hla : l≤a) (hau : a≤u)
      (cj : 2*(1+u)*(1+u)^2≤2500*l*(9/100)) (cm : ((1+u)^2)^2≤1250*l*(207/1000)^2) :
      J≤9/100*W ∧ ‖M‖≤207/1000*W :=
    compact_strong_cell (D:=2500) (by norm_num) hla hau hl hW hmR.le hJ hx (norm_nonneg _)
      (floor u hau) (by linarith only [hX]) hj hn cj (by linarith only [cm])
  have floor9 (hl : 2≤a) (hu : a≤4) : (m:ℝ)≤9*W := by
    apply physical_floor_of_scalars (by omega) v ζ hζ (c:=1/3) (by norm_num) (by norm_num) _ (by norm_num) hd
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]
  have floor14 (hl : 4≤a) : (m:ℝ)≤14*W := by
    apply physical_floor_of_scalars (by omega) v ζ hζ (c:=27/100) (by norm_num) (by norm_num) _ (by norm_num) hd
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha6),hl,ha6]
  have hstats : J≤9/100*W ∧ ‖M‖≤207/1000*W := by
    by_cases h0 : a≤21/1000
    · have hfl := floor (21/1000) h0
      have hμsmall := v.median_small_reciprocal hm (by linarith) ζ hζ
      have hmn : ‖M‖ ≤ (m:ℝ)*(9*a) := by
        dsimp only [M]
        rw [sum_eq_card_mul_mean (by omega),norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hμsmall hmR.le
      constructor
      · apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<1/100)).mp
        nlinarith only [mul_le_mul_of_nonneg_right ha hJ,hj,mul_le_mul_of_nonneg_right h0 hx,hX,hfl,hW]
      · nlinarith only [hmn,mul_le_mul_of_nonneg_right h0 hmR.le,hfl,hW]
    by_cases h1 : a≤1/40
    · exact cells _ _ (by norm_num) (le_of_not_ge h0) h1 (by norm_num) (by norm_num)
    by_cases h2 : a≤11/200
    · exact cells _ _ (by norm_num) (le_of_not_ge h1) h2 (by norm_num) (by norm_num)
    by_cases h3 : a≤3/20
    · exact cells _ _ (by norm_num) (le_of_not_ge h2) h3 (by norm_num) (by norm_num)
    by_cases h4 : a≤2/5
    · exact cells _ _ (by norm_num) (le_of_not_ge h3) h4 (by norm_num) (by norm_num)
    by_cases h5 : a≤3/4
    · exact cells _ _ (by norm_num) (le_of_not_ge h4) h5 (by norm_num) (by norm_num)
    by_cases h6 : a≤113/100
    · exact cells _ _ (by norm_num) (le_of_not_ge h5) h6 (by norm_num) (by norm_num)
    by_cases h7 : a≤37/25
    · exact cells _ _ (by norm_num) (le_of_not_ge h6) h7 (by norm_num) (by norm_num)
    by_cases h8 : a≤7/4
    · exact cells _ _ (by norm_num) (le_of_not_ge h7) h8 (by norm_num) (by norm_num)
    by_cases h9 : a≤2
    · exact cells _ _ (by norm_num) (le_of_not_ge h8) h9 (by norm_num) (by norm_num)
    by_cases hu : a≤4
    · exact compact_strong_cell (D:=2500) (by norm_num) (le_of_not_ge h9) hu (by norm_num)
        hW hmR.le hJ hx (norm_nonneg _) (floor9 (le_of_not_ge h9) hu)
        (by linarith only [hX]) hj hn (by norm_num) (by norm_num)
    exact compact_strong_cell (D:=2500) (by norm_num) (le_of_not_ge hu) ha6 (by norm_num)
      hW hmR.le hJ hx (norm_nonneg _) (floor14 (le_of_not_ge hu))
      (by linarith only [hX]) hj hn (by norm_num) (by norm_num)
  have h14 : (m:ℝ)≤14*W := by
    by_cases h2 : a≤2
    · linarith only [floor 2 h2,hW]
    by_cases h4 : a≤4
    · linarith only [floor9 (le_of_not_ge h2) h4,hW]
    exact floor14 (le_of_not_ge h4)
  exact ⟨hstats.1,hstats.2,by change M.re≤_; linarith only [h14,hX,hW]⟩

end Borcea
