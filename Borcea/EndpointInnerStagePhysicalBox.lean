import Borcea.EndpointInnerStageRows
import Borcea.EndpointInnerStageOrdinaryCover

namespace Borcea
open BorceaVariance InnerRatioGrid InnerSignedAnnulus

/-- Translate a rational integral certificate into an exclusion on its physical degree interval. -/
theorem EndpointViolation.inner_stage_integral_box {m ml mu : ℕ} (hm : 1000≤ml)
    (hmL : ml≤m) (hmU : m≤mu)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {r : ℝ} (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hs1 : secondMoment (reciprocalFamily a ζ)≤1)
    (b : Row) (S L K D : ℚ) (hb : b.radius.Contains a)
    (hr : b.ratio.Contains r) (hr0 : 0≤r) (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hlo : 0≤(b.radius.lo:ℝ)) (hA : (b.radius.hi:ℝ)≤19/50)
    (hyL : (b.mass.lo:ℝ)≤(ml:ℝ)*(b.radius.lo:ℝ)^2*(S:ℝ))
    (hyU : (mu:ℝ)*(b.radius.hi:ℝ)^2≤(b.mass.hi:ℝ))
    (hD : 0≤(D:ℝ)) (hc : (b.ratio.hi:ℝ)≤1/2 ∨ ((b.ratio.hi:ℝ)≤9/10 ∧ (4/5:ℝ)*(b.radius.hi:ℝ)≤(D:ℝ)))
    (hbudget : (K:ℝ)≤1-2/31-1/1000-(D:ℝ))
    (cert : High.Covered b S L K)
    (hlevel : L=17/5 ∨ (L=9/2 ∧ 7/25≤a ∧ r≤1/2)) : False := by
  let s := secondMoment (reciprocalFamily a ζ)
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg _
  have hml : (ml:ℝ)≤m := by exact_mod_cast hmL
  have hmu : (m:ℝ)≤mu := by exact_mod_cast hmU
  have mulL := mul_le_mul hml (pow_le_pow_left₀ hlo hb.1 2) (sq_nonneg _) (Nat.cast_nonneg m)
  have mulU := mul_le_mul hmu (pow_le_pow_left₀ v.radius_pos.le hb.2 2) (sq_nonneg _) (Nat.cast_nonneg mu)
  have hy : b.mass.Contains (a^2*((m:ℝ)*s)) := by
    constructor
    · apply hyL.trans
      have H := mul_le_mul_of_nonneg_left hS (mul_nonneg (Nat.cast_nonneg ml) (sq_nonneg (b.radius.lo:ℝ)))
      nlinarith only [H,mul_le_mul_of_nonneg_right mulL hs0]
    · apply le_trans _ hyU
      nlinarith only [mul_le_mul_of_nonneg_right mulU hs0,
        mul_le_mul_of_nonneg_left hs1 (mul_nonneg (Nat.cast_nonneg mu) (sq_nonneg (b.radius.hi:ℝ)))]
  have hrs : r*s≤r := mul_le_of_le_one_right hr0 hs1
  have hd : 2*(mean (reciprocalFamily a ζ)).re-a≤(D:ℝ) := by
    change (mean (reciprocalFamily a ζ)).re=r*a*s at hR
    rcases hc with small|⟨large,upper⟩
    · have hh : r*s≤1/2 := (hrs.trans hr.2).trans small
      nlinarith only [hR,hD,mul_le_mul_of_nonneg_right hh v.radius_pos.le]
    · have hh : r*s≤9/10 := (hrs.trans hr.2).trans large
      nlinarith only [hR,upper,hb.2,mul_le_mul_of_nonneg_right hh v.radius_pos.le]
  exact v.inner_stage_integral_row (by omega) ζ hζ b hb hA hr hR hy hS hs1 hr0
    hD hd hbudget cert hlevel

end Borcea
