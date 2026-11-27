import Borcea.EndpointExteriorBeta

namespace Borcea

/-- The two normalized physical budgets read by the archived one-circle and signed
collision checkers, including the signed cap on the large-root count. -/
theorem exterior_archive_budgets {n H p : ℕ} {a T M B : ℝ} (hn : 0<n)
    (hH : 0<H) (hB : 0≤B) (hT : 0<T) (ha : 1≤a) (hTa : T<a) (hcard : H+p+1=n)
    (hu : (p:ℝ)*(a-T)+T*B ≤ (n:ℝ)-1)
    (hs : T*(a-1)*B ≤ (a-T)*((H:ℝ)-(p:ℝ)*a)+a*T*M) :
    let h := (H:ℝ)/n
    let y := 1/a
    let r := (p:ℝ)*a/n
    let τ := 1/T
    let x := B/H
    let D := M*a/n
    h*x ≤ τ*(1-r)+(p:ℝ)/n ∧
    (1-y)*h*x ≤ (τ-y)*(h-r)+D*y ∧ r ≤ (1+D*y/(τ-y))/(1+y) := by
  let h := (H:ℝ)/n
  let y := 1/a
  let r := (p:ℝ)*a/n
  let τ := 1/T
  let x := B/H
  let D := M*a/n
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hH' : 0<(H:ℝ) := by exact_mod_cast hH
  have ha' : 0<a := by linarith
  have hτ : 0<τ-y := sub_pos.mpr (one_div_lt_one_div_of_lt hT hTa)
  have hy : 0≤y := by dsimp [y]; positivity
  have hy1 : y≤1 := (div_le_one ha').mpr ha
  have hh : 0≤h := by dsimp [h]; positivity
  have hx : 0≤x := div_nonneg hB hH'.le
  change h*x ≤ τ*(1-r)+(p:ℝ)/n ∧ (1-y)*h*x ≤ (τ-y)*(h-r)+D*y ∧ _
  constructor
  · apply (mul_le_mul_iff_left₀ (mul_pos hn' hT)).mp
    dsimp [h,x,τ,r]
    field_simp
    nlinarith only [hu]
  have hsign : (1-y)*h*x ≤ (τ-y)*(h-r)+D*y := by
    apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos hn' ha') hT)).mp
    dsimp [h,x,τ,y,r,D]
    field_simp
    nlinarith only [hs]
  refine ⟨hsign,?_⟩
  change r ≤ (1+D*y/(τ-y))/(1+y)
  have hs0 : 0≤(τ-y)*(h-r)+D*y := (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy1) hh) hx).trans hsign
  have hc : h+r*y ≤ 1 := by
    have hc' : (H:ℝ)+p+1=n := by exact_mod_cast hcard
    dsimp [h,r,y]; field_simp; nlinarith
  apply (le_div_iff₀ (by linarith : 0<1+y)).mpr
  have hp : r-h ≤ D*y/(τ-y) := (le_div_iff₀ hτ).mpr (by nlinarith only [hs0])
  linarith only [hp,hc]

end Borcea
