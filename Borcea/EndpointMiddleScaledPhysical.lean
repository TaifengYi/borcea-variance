import Borcea.EndpointMiddleScaledGeometry

namespace Borcea.ScaledDrift
open BorceaVariance

def Covers (N g₀ : ℚ) : Prop := ∀ a X g j : ℝ, Stats N a X g j →
  1/10≤a → a≤6 → (g₀:ℝ)≤g → g≤53/10 → 0≤j → j≤1 →
    ∃ b : Box, 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ (5/2)/(b.root:ℝ)≤(b.lo:ℝ) ∧
      (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ j≤(b.imag:ℝ) ∧ price b≤81/100

theorem physical_stats {m : ℕ} (hm : 299≤m) {N g₀ : ℚ} (n0 : 0<(N:ℝ)) (nM : (N:ℝ)≤m)
    (_g0 : 0≤(g₀:ℝ)) (sg : 10000*(g₀:ℝ)^2≤N)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (_ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    let q := reciprocalFamily a ζ
    let W := ∑k, ‖q k‖^2
    let R := ∑k, (q k).re
    let J := ∑k, (q k).im^2
    let X := Real.sqrt W
    let g := R/X
    let j := J/W
    Stats N a X g j ∧ (g₀:ℝ)≤g ∧ g≤53/10 ∧ j≤1 ∧ X^2=W ∧ g*X=R ∧ j*W=J := by
  let q := reciprocalFamily a ζ
  let W := ∑k, ‖q k‖^2
  let R := ∑k, (q k).re
  let J := ∑k, (q k).im^2
  let s := secondMoment q
  let μ := (mean q).re
  let X := Real.sqrt W
  let g := R/X
  let j := J/W
  have ap := v.radius_pos
  have hm0 : 0<m := by omega
  have mp := n0.trans_le nM
  have ww : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have rr : R=(m:ℝ)*μ := by change R=(m:ℝ)*(R/(m:ℝ)); field_simp
  obtain ⟨wm,mw,r0,angle,_,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  rw [Complex.re_sum] at r0 angle
  change W≤(m:ℝ) at wm
  change (m:ℝ)≤(1+a)^2*W at mw
  change 0≤R at r0
  change a*J≤2*(1+a)*R at angle
  have wp : 0<W := by
    by_contra! he
    linarith only [mw,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+a)) he,mp]
  have xp : 0<X := Real.sqrt_pos.mpr wp
  have hx : X^2=W := Real.sq_sqrt wp.le
  have gx : g*X=R := div_mul_cancel₀ _ xp.ne'
  have jw : j*W=J := div_mul_cancel₀ _ wp.ne'
  have gp : 0≤g := div_nonneg r0 xp.le
  have jp : 0≤j := div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) wp.le
  have jo : j≤1 := by
    apply (div_le_one wp).mpr
    apply Finset.sum_le_sum
    intro k _
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq_nonneg (q k).re]
  have Rlo : (m:ℝ)≤100*R := by
    change 1/100≤μ at hlo
    nlinarith only [rr,mul_le_mul_of_nonneg_left hlo mp.le]
  have gL : (g₀:ℝ)≤g := by
    by_contra! h
    have one := pow_lt_pow_left₀ h gp (by decide : 2≠0)
    have two := pow_le_pow_left₀ mp.le Rlo 2
    have same : g^2*W=R^2 := by rw [←hx,←mul_pow,gx]
    nlinarith only [mul_lt_mul_of_pos_right one wp,two,same,mul_le_mul_of_nonneg_right sg wp.le,
      mul_le_mul nM wm wp.le mp.le,nM]
  have gU : g≤53/10 := by
    have E := v.middle_positive_energy_lt_twentyEight (by omega) ζ hζ ha6 (lt_of_lt_of_le (by norm_num) hlo) hscale
    change (m:ℝ)*μ^2<28*s at E
    have same : g^2*W=R^2 := by rw [←hx,←mul_pow,gx]
    by_contra! hh
    nlinarith only [mul_lt_mul_of_pos_left E mp,same,congrArg (fun x:ℝ=>x^2) rr,ww,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤53/10) hh.le 2) wp.le,wp]
  have scaled : 6*R≤a*W := by
    change 6*μ≤a*s at hscale
    rw [rr,ww]
    nlinarith only [mul_le_mul_of_nonneg_left hscale mp.le]
  have stat : Stats N a X g j := by
    refine ⟨ap,xp,gp,jp,(by rw [hx];exact nM.trans mw),(by rw [mul_assoc,gx];exact nM.trans Rlo),?_,?_,?_,?_,?_⟩
    · intro h2
      have H := v.outer_radius_two_floor hm0 ζ hζ h2
      change (m:ℝ)≤a*W+(5/2*a-1)*R at H
      rw [hx,mul_assoc _ g X,gx]
      exact nM.trans H
    · intro h3
      have H := v.outer_angular_floor hm0 ζ hζ h3 ha6
      change (m:ℝ)+outerAngularCoefficient a*J≤a*W+(2*a-1)*R at H
      rw [hx,mul_assoc _ j W,jw,mul_assoc _ g X,gx]
      linarith only [H,nM]
    · apply (mul_le_mul_iff_left₀ xp).mp
      nlinarith only [angle,congrArg (fun t:ℝ=>a*j*t) hx,
        congrArg (fun t:ℝ=>a*t) jw,congrArg (fun t:ℝ=>2*(1+a)*t) gx]
    · apply (mul_le_mul_iff_left₀ (mul_pos ap wp)).mp
      nlinarith only [mul_le_mul_of_nonneg_left scaled (show 0≤1+a by positivity),angle,
        congrArg (fun t:ℝ=>a*t) jw]
    · intro c d cp c1 ac d0 prod gd
      have μd : μ≤d := by
        apply (mul_le_mul_iff_right₀ mp).mp
        rw [←rr,←gx]
        exact gd.trans (mul_le_mul_of_nonneg_right nM d0)
      have H := v.compact_slack_floor hm0 ζ hζ (d:=d) (c:=c) (K:=1/c^2) cp.le c1 ac
        (by positivity) prod (by rw [one_div,inv_mul_cancel₀ (by positivity : c^2≠0)]) μd
      change (m:ℝ)≤1/c^2*W at H
      rw [one_div_mul_eq_div] at H
      rw [hx]
      exact (mul_le_mul_of_nonneg_right nM (sq_nonneg c)).trans ((le_div_iff₀ (sq_pos_of_pos cp)).mp H)
  exact ⟨stat,gL,gU,jo,hx,gx,jw⟩

theorem physical {m : ℕ} (hm : 5000≤m) {N g₀ : ℚ} (n0 : 0<(N:ℝ)) (nM : (N:ℝ)≤m)
    (g0 : 0≤(g₀:ℝ)) (sg : 10000*(g₀:ℝ)^2≤N) (cov : Covers N g₀)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑k, ‖q k‖^2
  let R := ∑k, (q k).re
  let J := ∑k, (q k).im^2
  let s := secondMoment q
  let μ := (mean q).re
  let X := Real.sqrt W
  let g := R/X
  let j := J/W
  obtain ⟨stat,gL,gU,jo,hx,gx,jw⟩ := physical_stats (by omega : 299≤m) n0 nM g0 sg v ζ hζ ha ha6 hlo hscale
  change X^2=W at hx
  have xp := stat.xp
  have wp : 0<W := by rw [←hx];exact sq_pos_of_pos xp
  have jp := stat.jp
  obtain ⟨b,br,bx,hg,gl,gu,hG,ij,test⟩ := cov a X g j stat ha ha6 gL gU jp jo
  apply excludes hm v ζ hζ ha ha6 hscale b hx br bx hg
    ((mul_le_mul_of_nonneg_right gl xp.le).trans_eq gx) (gx.symm.trans_le (mul_le_mul_of_nonneg_right gu xp.le)) hG
    (jw.symm.trans_le (mul_le_mul_of_nonneg_right ij wp.le)) test

end Borcea.ScaledDrift
