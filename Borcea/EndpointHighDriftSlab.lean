import Borcea.EndpointBridgeRadialTraceProbe
import Borcea.EndpointMediumShiftPrices

namespace Borcea.HighDrift
open BorceaVariance
open scoped ComplexConjugate

/-- Combine a bound for the shifted polynomial with the radial deviation on a determinant slab. -/
theorem slab_shift_with {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {x d G w I H V : ℝ} (E : ℝ→ℝ) (hd : 0<d)
    (hlo : d≤∏j,‖(a:ℂ)-ζ j‖) (hhi : (∏j,‖(a:ℂ)-ζ j‖)≤G)
    (hw : 0≤w) (hI : 0≤I) (hH : 0≤H)
    (hmu : |(mean (reciprocalFamily a ζ)).re|≤V)
    (hrad : (G≤(m:ℝ)*(a-(mean (reciprocalFamily a ζ)).re-w)) ∨
      w≤(∑ j, |‖z j‖-1|)/((m:ℝ)+1))
    (hsmall : V^2+(I+G/(m:ℝ))^2≤H^2)
    (hprice : ∀ u : ℝ, 0≤u → u≤(∑ j, |‖z j‖-1|)/((m:ℝ)+1) →
      ‖(rootPoly z).eval (x:ℂ)‖≤Real.exp (E u)) :
    let q := reciprocalFamily a ζ
    let n := (m:ℝ)+1
    let M := (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/‖(rootPoly z).derivative.eval (z i)‖
    ‖mean q‖*M ≤ max (H*Real.exp (E w)/d)
        (Real.exp (E I)/d) := by
  intro q n M
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j, |‖z j‖-1|)/n
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hn : 0<n := by dsimp only [n];positivity
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hD : 1≤D := Finset.one_le_prod fun j _=>(far j).le
  have hDp := zero_lt_one.trans_le hD
  have hDq : ‖(rootPoly z).derivative.eval (z i)‖=n*D := CompactFock.fock_marked_derivative v ζ hζ
  have hDqpos := norm_pos_iff.mpr v.simple
  have hnorm : ‖mean q‖≤1 := QuadraticTangZhang.norm_meanComplex_le_one hm q
    (secondMoment_reciprocal_lt_one hm a ζ far).le
  have Mgo : M≤D⁻¹*‖(rootPoly z).eval (x:ℂ)‖ := by
    dsimp only [M];rw [hDq,div_le_iff₀ (mul_pos hn hDp)]
    rw [show D⁻¹*‖(rootPoly z).eval (x:ℂ)‖*(n*D)=n*‖(rootPoly z).eval (x:ℂ)‖ by field_simp [hDp.ne']]
    dsimp only [n];linarith only [norm_nonneg ((rootPoly z).eval (x:ℂ))]
  have M0 : 0≤M := by dsimp only [M];positivity
  have normle := mul_le_of_le_one_left M0 hnorm
  have f := v.reciprocal_drift_radial_deviation hm ζ hζ
  change max 0 (‖(a:ℂ)-conj (mean q)‖-(D-D⁻¹)/(m:ℝ))≤ω at f
  change D≤G at hhi
  have dgap : ‖(a:ℂ)-conj (mean q)‖≤ω+G/(m:ℝ) := by
    have d := (le_max_right _ _).trans f
    have dg : (D-D⁻¹)/(m:ℝ)≤G/(m:ℝ) := div_le_div_of_nonneg_right (by linarith only [hhi,inv_nonneg.mpr hDp.le]) hmR.le
    linarith only [d,dg]
  have wle : w≤ω := by
    rcases hrad with hg|hg
    · have hc := Complex.re_le_norm ((a:ℂ)-conj (mean q))
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at hc
      change G≤(m:ℝ)*(a-(mean q).re-w) at hg
      nlinarith only [hc,dgap,(div_le_iff₀' hmR).mpr hg]
    · exact hg
  have radial (u : ℝ) (hu : 0≤u) (hω : u≤ω) :
      M≤Real.exp (E u)/d := by
    have H := hprice u hu hω
    have hi : D⁻¹≤d⁻¹ := (inv_le_inv₀ hDp hd).mpr hlo
    exact Mgo.trans ((mul_le_mul hi H (norm_nonneg _) (inv_nonneg.mpr hd.le)).trans_eq (by ring))
  by_cases high : I≤ω
  · exact (normle.trans (radial I hI high)).trans (le_max_right _ _)
  apply le_trans _ (le_max_left _ _)
  have hi := Complex.abs_im_le_norm ((a:ℂ)-conj (mean q))
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.conj_im,zero_sub,neg_neg] at hi
  have hib : |(mean q).im|≤I+G/(m:ℝ) := by linarith only [hi,dgap,lt_of_not_ge high]
  have hrb : |(mean q).re|≤V := hmu
  have normH : ‖mean q‖≤H := by
    apply (sq_le_sq₀ (norm_nonneg _) hH).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have hi2 := pow_le_pow_left₀ (abs_nonneg _) hib 2
    have hr2 := pow_le_pow_left₀ (abs_nonneg _) hrb 2
    rw [sq_abs] at hi2 hr2
    nlinarith only [hi2,hr2,hsmall]
  exact (mul_le_mul normH (radial w hw wle) M0 hH).trans_eq (by ring)

/-- The normalized shifted product on one bounded determinant slab. -/
theorem slab_shift {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {x d G w I H V : ℝ} (hx : 0≤x) (hx1 : x≤1/10) (hd : 0<d)
    (hlo : d≤∏j,‖(a:ℂ)-ζ j‖) (hhi : (∏j,‖(a:ℂ)-ζ j‖)≤G)
    (hw : 0≤w) (hI : 0≤I) (hH : 0≤H)
    (hmu : |(mean (reciprocalFamily a ζ)).re|≤V)
    (hrad : (G≤(m:ℝ)*(a-(mean (reciprocalFamily a ζ)).re-w)) ∨
      w≤(∑ j, |‖z j‖-1|)/((m:ℝ)+1))
    (hsmall : V^2+(I+G/(m:ℝ))^2≤H^2) :
    let q := reciprocalFamily a ζ
    let n := (m:ℝ)+1
    let M := (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/‖(rootPoly z).derivative.eval (z i)‖
    ‖mean q‖*M ≤ max (H*Real.exp (n*(13/25*x^2-w^2/8))/d)
        (Real.exp (n*(13/25*x^2-I^2/8))/d) := by
  apply slab_shift_with hm v ζ hζ (fun u => ((m:ℝ)+1)*(13/25*x^2-u^2/8)) hd hlo hhi hw hI hH hmu hrad hsmall
  intro u hu hω
  have H := median_radial_gaussian_disk_fifty_two (by omega : 0<m+1) z v.total v.median hu
    (by simpa only [Nat.cast_add,Nat.cast_one] using hω) (x:ℂ)
    (by simpa only [Complex.norm_of_nonneg hx] using hx1)
  simpa only [Complex.norm_of_nonneg hx,Nat.cast_add,Nat.cast_one] using H

end Borcea.HighDrift
