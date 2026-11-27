import Borcea.EndpointNearMedianCertificates
import Borcea.EndpointNearEquality300

namespace Borcea
open BorceaVariance

theorem exclusion_of_profile_cover {accept : EndpointProfile.Box → Bool} {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    {al ah sl uh : ℚ} (al0 : 0<al) (sl0 : 0<sl) (uh0 : 0≤uh)
    (floorOk : sl*(1+ah)^2≤1) (upperOk : 1≤uh*(al^2*sl))
    (cover : ∀ {a s u : ℝ}, EndpointProfile.fits ⟨al,ah,sl,1,0,uh⟩ a s u →
      ∃ c, accept c=true ∧ EndpointProfile.fits c a s u)
    (ha : (al:ℝ) ≤ a) (hA : a ≤ (ah:ℝ)) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (eliminate : ∀ (h : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4)
      (b : EndpointProfile.Box), accept b = true → EndpointProfile.fits b a (secondMoment (reciprocalFamily a ζ))
      ((1-factorMean (reciprocalFamily a ζ) a 1)/(a^2*secondMoment (reciprocalFamily a ζ))) → False) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let g := 1-factorMean q a 1
  let u := g/(a^2*s)
  have hm0 : 0<m := by omega
  have hap := v.radius_pos
  have hf : 1/(1+a)^2 ≤ s := by
    have h := v.floor; rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hl : 0 < (al:ℝ) := by exact_mod_cast al0
  have hs0' : 0 < (sl:ℝ) := by exact_mod_cast sl0
  have hsl : (sl:ℝ) ≤ s := by
    apply le_trans _ hf
    rw [le_div_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith : 1+a≤1+(ah:ℝ)) 2
    exact (mul_le_mul_of_nonneg_left h hs0'.le).trans (by exact_mod_cast floorOk)
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s ≤ 1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hs0 : 0<s := by linarith
  have hK := factorMean_nonneg q a 1
  have hUH : u ≤ (uh:ℝ) := by
    dsimp only [u,g]
    apply (div_le_iff₀ (by positivity)).mpr
    have hsy := mul_le_mul (pow_le_pow_left₀ hl.le ha 2) hsl hs0'.le (sq_nonneg a)
    have hbu : (1:ℝ) ≤ (uh:ℝ)*((al:ℝ)^2*sl) := by exact_mod_cast upperOk
    nlinarith only [mul_le_mul_of_nonneg_left hsy (Rat.cast_nonneg.mpr uh0),hbu,hK]
  by_contra! hdev
  have hgap := v.factor_gap_of_small_deviation hm0 ζ hζ hdev
  change a^2*s ≤ (8*a+4)*g at hgap
  have hg : 0≤g := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sq_nonneg a) hs0.le).trans hgap) (by positivity)
  have hU : 0≤u := div_nonneg hg (mul_nonneg (sq_nonneg a) hs0.le)
  obtain ⟨b,hb,hfit⟩ := cover (a:=a) (s:=s) (u:=u)
    ⟨ha,hA,hsl,by simpa using hs1,by simpa using hU,hUH⟩
  exact eliminate hdev b hb hfit


private theorem exclusion_of_cover {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    {al ah sl uh : ℚ} (al0 : 0<al) (sl0 : 0<sl) (uh0 : 0≤uh)
    (floorOk : sl*(1+ah)^2≤1) (upperOk : 1≤uh*(al^2*sl))
    (cover : ∀ {a s u : ℝ}, EndpointProfile.fits ⟨al,ah,sl,1,0,uh⟩ a s u →
      ∃ c, EndpointProfile.accepts c=true ∧ EndpointProfile.fits c a s u)
    (ha : (al:ℝ) ≤ a) (hA : a ≤ (ah:ℝ)) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  exact exclusion_of_profile_cover hm v al0 sl0 uh0 floorOk upperOk cover ha hA ζ hζ
    (EndpointProfile.box_excludes hm v ζ hζ)

/-- The complete interval from 0.2 to 0.85 in degrees at least 300. -/
theorem EndpointViolation.fifth_to_seventeen_twentieths_deviation_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/5 ≤ a) (hA : a ≤ 17/20) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  apply exclusion_of_cover hm v (al:=0.2) (ah:=0.85) (sl:=0.28) (uh:=90)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    EndpointProfile.fifth_to_seventeen_twentieths_cover (by norm_num; linarith) (by norm_num; linarith) ζ hζ

theorem EndpointViolation.middle_deviation_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/5 ≤ a) (hA : a ≤ 14/25) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  exact v.fifth_to_seventeen_twentieths_deviation_from300 hm ha (by linarith) ζ hζ

/-- The complete outer interval from 1.65 to six in degrees at least 300. -/
theorem EndpointViolation.outer_deviation_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 33/20 ≤ a) (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
  by_cases h2 : 2≤a
  · exact v.two_to_six_deviation_gt_from300 hm h2 hA ζ hζ
  apply exclusion_of_cover hm v (al:=1.65) (ah:=2) (sl:=0.11) (uh:=4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    EndpointProfile.Outer.thirty_three_twentieths_to_two_cover (by norm_num; linarith) (by norm_num; linarith) ζ hζ

end Borcea
