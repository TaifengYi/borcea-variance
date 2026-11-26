import Borcea.CriticalFractionalDual

namespace Borcea.FiniteExclusions

noncomputable def rayDirection (A B y : ℝ) : ℝ := if B<y then 1 else if y<A then -1 else 0

private theorem distance_support {A B y z : ℝ} (hAB : A≤B) :
    rayDistance A B y+rayDirection A B y*(z-y) ≤ rayDistance A B z := by
  unfold rayDistance rayDirection
  split_ifs with hp hn
  · rw [max_eq_right (by linarith : A-y≤y-B),max_eq_right (by linarith : 0≤y-B)]
    linarith only [(le_max_right (A-z) (z-B)).trans (le_max_right 0 _)]
  · rw [max_eq_left (by linarith : y-B≤A-y),max_eq_right (by linarith : 0≤A-y)]
    linarith only [(le_max_left (A-z) (z-B)).trans (le_max_right 0 _)]
  · rw [max_eq_left (max_le (by linarith : A-y≤0) (by linarith : y-B≤0))]
    simpa using le_max_left 0 (max (A-z) (z-B))

private theorem power_support {r y t : ℝ} (hr : 0≤r) (hy : 0≤y) (ht : 1≤t) :
    r^t + t*(r^t/r)*(y-r) ≤ y^t := by
  rcases eq_or_lt_of_le hr with hr|hr
  · subst r; simp [Real.zero_rpow (by linarith : t≠0),Real.rpow_nonneg hy]
  have he := one_add_mul_self_le_rpow_one_add (s:=y/r-1)
    (by linarith [div_nonneg hy hr.le]) ht
  rw [show 1+(y/r-1)=y/r by ring,Real.div_rpow hy hr.le,le_div_iff₀ (Real.rpow_pos_of_pos hr _)] at he
  apply le_trans (le_of_eq ?_) he
  field_simp [hr.ne']

private theorem signed_remainder {c e d : ℝ} (he : 0≤e) (hd : e≤d) : -|c| * d ≤ c*e := by
  nlinarith only [mul_nonneg (by linarith [neg_abs_le c] : 0≤c+|c|) he,
    mul_le_mul_of_nonneg_left hd (abs_nonneg c)]

private theorem rational_log_support (k l h : ℝ) {u : ℝ} (hu : 0≤u) (hh : 0≤h) :
    k+l+(-k-2*l+h)*u-(|k|+3*|l|+h/2)*u^2 ≤ k/(1+u)+l/(1+u)^2+h*Real.log (1+u) := by
  have hp : 0 < 1+u := by linarith
  have h1 : 0 ≤ 1/(1+u)-(1-u) := by
    rw [sub_nonneg,le_div_iff₀ hp]; nlinarith [sq_nonneg u]
  have h2 : 1/(1+u)-(1-u) ≤ u^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]; nlinarith only [pow_nonneg hu 3]
  have h3 : 0 ≤ 1/(1+u)^2-(1-2*u) := by
    rw [sub_nonneg,le_div_iff₀ (sq_pos_of_pos hp)]
    nlinarith only [sq_nonneg u,pow_nonneg hu 3]
  have h4 : 1/(1+u)^2-(1-2*u) ≤ 3*u^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (sq_pos_of_pos hp)]
    nlinarith only [pow_nonneg hu 3,pow_nonneg hu 4]
  have hg : u-u^2/2 ≤ Real.log (1+u) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hu)
    rw [le_div_iff₀ (by linarith : 0<u+2)]
    nlinarith only [pow_nonneg hu 3]
  have sk := signed_remainder (c:=k) h1 h2
  have sl := signed_remainder (c:=l) h3 h4
  have sh := mul_le_mul_of_nonneg_left hg hh
  linear_combination sk + sl + sh

private theorem concave_quadratic_min {u v P Q : ℝ} (hu : 0≤u) (huv : u≤v) (hQ : 0≤Q) :
    min 0 (P*v-Q*v^2) ≤ P*u-Q*u^2 := by
  have hm := mul_le_mul_of_nonneg_left huv hQ
  by_cases h : 0≤P-Q*v
  · exact (min_le_left _ _).trans (by nlinarith only [mul_nonneg (by linarith : 0≤P-Q*u) hu])
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (by linarith : 0≤Q*v-P),
      mul_le_mul_of_nonneg_right hm hu]

/-- A certified lower bound for the whole closed radial bin
`b≤x≤b*(1+d)`. The dimensionless displacement `d` equals the step divided
by the left endpoint. The formula is the tangent minus the manuscript's
one-sided second-derivative allowance. -/
noncomputable def criticalRayBin (A B t c₁ c₂ L h sg b d : ℝ) :=
  let k := sg/b
  let l := -c₂/b^2
  let r := rayDistance A B (sg*b)
  let P := -k-2*l+h-c₁*sg*b+L*t*(r^t/r)*rayDirection A B (sg*b)*sg*b
  criticalRay A B t c₁ c₂ L h sg b+min 0 (P*d-(|k|+3*|l|+h/2)*d^2)

theorem critical_ray_bin_le {A B t c₁ c₂ L h sg b d x : ℝ} (hAB : A≤B) (ht : 1≤t)
    (hL : 0≤L) (hh : 0≤h) (hb : 0<b) (hx : b≤x) (hx' : x≤b*(1+d)) :
    criticalRayBin A B t c₁ c₂ L h sg b d ≤ criticalRay A B t c₁ c₂ L h sg x := by
  let u := x/b-1
  let r := rayDistance A B (sg*b)
  let R := rayDistance A B (sg*x)
  let k := sg/b
  let l := -c₂/b^2
  let w := rayDirection A B (sg*b)
  have hu : 0≤u := by dsimp [u]; rw [sub_nonneg,le_div_iff₀ hb]; linarith
  have hud : u≤d := by dsimp [u]; rw [sub_le_iff_le_add,div_le_iff₀ hb]; linarith only [hx']
  have hux : b*(1+u)=x := by dsimp [u]; field_simp; ring
  have hlu : Real.log x=Real.log b+Real.log (1+u) := by
    rw [← hux,Real.log_mul hb.ne' (by positivity)]
  have hr : 0≤r := le_max_left _ _
  have hR : 0≤R := le_max_left _ _
  have hdist : r+w*(sg*x-sg*b) ≤ R := distance_support hAB
  have hbase := power_support hr hR ht
  have hp : r^t+t*(r^t/r)*(w*sg*b)*u ≤ R^t := by
    have hdis : w*(sg*x-sg*b)=(w*sg*b)*u := by nth_rw 1 [← hux]; ring
    rw [hdis] at hdist
    have hc : 0≤t*(r^t/r) := mul_nonneg (by linarith) (div_nonneg (Real.rpow_nonneg hr _) hr)
    linarith only [hbase,mul_le_mul_of_nonneg_left hdist hc]
  have hs := rational_log_support k l h hu hh
  have hk : k/(1+u)=sg/x := by dsimp [k]; rw [div_div, hux]
  have hl : l/(1+u)^2= -c₂/x^2 := by dsimp [l]; rw [div_div,← mul_pow,hux]
  rw [hk,hl] at hs
  let P := -k-2*l+h-c₁*sg*b+L*t*(r^t/r)*w*sg*b
  have hmin := concave_quadratic_min (P:=P) hu hud
    (by positivity : 0≤|k|+3*|l|+h/2)
  change criticalRay A B t c₁ c₂ L h sg b+min 0 (P*d-(|k|+3*|l|+h/2)*d^2) ≤ _
  apply (add_le_add_right hmin _).trans
  dsimp only [P,criticalRay]
  change k-c₁*sg*b-c₂/b^2+L*r^t+h*Real.log b+_ ≤ sg/x-c₁*sg*x-c₂/x^2+L*R^t+h*Real.log x
  have hneg : l= -(c₂/b^2) := by simp only [l,neg_div]
  rw [hneg] at hs ⊢
  rw [hlu]
  have hcost := mul_le_mul_of_nonneg_left hp hL
  linear_combination hs + hcost - c₁*sg*hux

end Borcea.FiniteExclusions
