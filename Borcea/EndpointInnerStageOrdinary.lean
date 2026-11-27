import Borcea.EndpointInnerStageImag
import Borcea.EndpointInnerSignedPrefixPrice
import Borcea.EndpointBridgeFockTerminal

namespace Borcea.InnerSignedAnnulus
open BorceaVariance FiniteCells InnerRatioGrid High CompactFock


theorem ordinary_sound {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) {r : ℝ} {S L m₀ : ℚ} (c : OrdinaryTrial) (ha : 1/10≤a) (hab : b.radius.Contains a)
    (ha1 : (b.radius.hi:ℝ)≤4/25) (hr : b.ratio.Contains r) (hr0 : 0<(b.ratio.lo:ℝ))
    (hx : b.mass.Contains ((m:ℝ)*a^2)) (hx0 : 0<(b.mass.lo:ℝ))
    (hS0 : 0<(S:ℝ)) (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hm₀ : (m₀:ℝ)≤m) (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hlog : Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(L:ℝ))
    (cert : ordinaryGood b S L m₀ c) : False := by
  obtain ⟨hn,hj,hk,hd,he,hcost⟩ := cert
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let X := (m:ℝ)*a^2
  let Y := a^2*((m:ℝ)*s)
  let n := (m:ℝ)+1
  let t := node c.nodes c.last
  have hm0 : 0<m := by omega
  have hp := v.radius_pos
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj' : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj')
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hs0 : 0<s := hS0.trans_le hS
  have hys : Y=X*s := by dsimp only [Y,X];ring
  have hy : (massRow b S).mass.Contains Y := by
    refine ⟨?_,?_⟩
    · change ((S*b.mass.lo:ℚ):ℝ)≤Y
      rw [Rat.cast_mul,hys,mul_comm (S:ℝ)]
      exact mul_le_mul hx.1 hS hS0.le (hx0.trans_le hx.1).le
    · change Y≤(b.mass.hi:ℝ)
      rw [hys];exact (mul_le_of_le_one_right (hx0.trans_le hx.1).le hs1).trans hx.2
  have y0 : 0<((massRow b S).mass.lo:ℝ) := by change 0<((S*b.mass.lo:ℚ):ℝ);rw [Rat.cast_mul];positivity
  have hbefore := prefix_price hm0 v ζ hζ (massRow b S) (S:=S) (L:=L) hn hj hab
    (by change (b.radius.hi:ℝ)<1;linarith only [ha1]) hr hy y0 hr0 hS0 hS rfl hR hlog
  have ib := capped_imag hm v ζ hζ b ha hab ha1 hr (hr0.trans_le hr.1).le hx hR
  have him : (⟨-imagUpper b,imagUpper b⟩:Interval).Contains ((mean q).im/a) := by
    rcases abs_le.mp ib with ⟨b₁,b₂⟩
    exact ⟨by simpa using b₁,b₂⟩
  have hre : (⟨S*b.ratio.lo,b.ratio.hi⟩:Interval).Contains ((mean q).re/a) := by
    change (mean q).re=r*a*s at hR
    rw [hR,show r*a*s/a=r*s by field_simp]
    constructor
    · change ((S*b.ratio.lo:ℚ):ℝ)≤r*s
      rw [Rat.cast_mul,mul_comm (S:ℝ)]
      exact mul_le_mul hr.1 hS hS0.le (hr0.trans_le hr.1).le
    · exact (mul_le_of_le_one_right (hr0.trans_le hr.1).le hs1).trans hr.2
  have hN : (lowerDegree b m₀:ℝ)≤n := by
    simp only [lowerDegree,Rat.cast_max,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_pow]
    apply max_le (by dsimp only [n];linarith only [hm₀])
    have hi := (div_le_iff₀ (sq_pos_of_pos (hp.trans_le hab.2))).mpr
      (hx.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hab.2 2) (Nat.cast_nonneg m)))
    dsimp only [n];linarith only [hi]
  have Npos : 0<(lowerDegree b m₀:ℝ) := by
    simp only [lowerDegree,Rat.cast_max,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_pow]
    exact lt_of_lt_of_le (by positivity : 0<1+(b.mass.lo:ℝ)/(b.radius.hi:ℝ)^2) (le_max_right _ _)
  have ht0 : 0≤(t:ℝ) := by simp [t,node];positivity
  have ht1 : (t:ℝ)≤1 := by simp only [t,node,Rat.cast_div,Rat.cast_natCast];exact (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hj)
  have ht := signed_ordinary_cost hm v (mean q) hab.1 hab.2 (by linarith only [ha1]) Npos hN hx hre him ht0 ht1
    (Rat.cast_pos.mpr hk) (by simpa [t] using (Rat.cast_le (K:=ℝ)).mpr hd) he
  let D := ∏j,‖(a:ℂ)-ζ j‖
  have hD : 1≤D := Finset.one_le_prod fun j _=>(hfar j).le
  have hnon : 0≤signedTerm z a (mean q) t := div_nonneg (norm_nonneg _) (by positivity)
  have H := (div_le_self hnon hD).trans ht
  change signedTerm z a (mean q) t/D ≤ (ordinaryTerminal b S m₀ t c.disk:ℝ) at H
  dsimp only at hbefore
  have H' := (Rat.cast_lt (K:=ℝ)).mpr hcost
  push_cast at H'
  linarith only [H,hbefore,H']

end Borcea.InnerSignedAnnulus

