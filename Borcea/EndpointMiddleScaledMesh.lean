import Borcea.EndpointMiddleScaledChord

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

def sumPrice (cost : ℕ→ℚ) : ℚ :=
  ∑ j ∈ Finset.range 160, ((node (j+1))^2-(node j)^2)/2*cost j

theorem mesh_bound (F : ℝ→ℝ) (hF : Continuous F) (cost : ℕ→ℚ) (pn : ∀j, 0≤cost j)
    {a W X : ℝ} (ha : 0≤a) (hX : 0<X) (hx : X^2=W)
    (point : ∀j u,0≤u → u≤a → (node j:ℝ)≤u*X → u*X≤(node (j+1):ℝ) → F u≤W*(cost j:ℝ)) :
    (∫u in (0:ℝ)..min a (20/X),u*F u)≤(sumPrice cost:ℝ) := by
  let p (j : ℕ) := min a ((node j:ℝ)/X)
  let G (u : ℝ) := u*F u
  have hc : Continuous G := continuous_id.mul hF
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=p) (n:=160)
    (fun j _ => hc.intervalIntegrable (p j) (p (j+1)) (μ:=volume))
  have h0 : p 0=0 := by simp [p,node,min_eq_right ha]
  have h1 : p 160=min a (20/X) := by norm_num [p,node]
  have xx := hX
  have hw : 0≤W := hx ▸ sq_nonneg X
  rw [h0,h1] at S
  change (∫u in (0:ℝ)..min a (20/X),G u)≤(sumPrice cost:ℝ)
  rw [←S,sumPrice,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  let l : ℝ := (node j:ℝ)
  let h : ℝ := (node (j+1):ℝ)
  let P : ℝ := (cost j:ℝ)
  have hl : 0≤l := by dsimp [l,node]; push_cast; positivity
  have hle : l≤h := by dsimp [l,h,node]; push_cast; linarith
  have hp : 0≤P := (Rat.cast_nonneg (K:=ℝ)).mpr (pn j)
  have p01 : p j≤p (j+1) := min_le_min_left _ (div_le_div_of_nonneg_right hle xx.le)
  have p0 : 0≤p j := le_min ha (div_nonneg hl xx.le)
  change _≤((((node (j+1))^2-(node j)^2)/2*cost j:ℚ):ℝ)
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
  change _≤(h^2-l^2)/2*P
  by_cases done : a≤l/X
  · have nj : p j=a := min_eq_left done
    have nj' : p (j+1)=a := min_eq_left (done.trans (div_le_div_of_nonneg_right hle xx.le))
    rw [nj,nj',intervalIntegral.integral_same]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hl hle 2)) (by norm_num)) hp
  have nj : p j=l/X := min_eq_right (le_of_not_ge done)
  have hu' : p (j+1)*X≤h := (le_div_iff₀ xx).mp (min_le_right _ _)
  have d (u : ℝ) (hu : u∈Icc (p j) (p (j+1))) : G u≤u*(W*P) := by
    have hu0 := p0.trans hu.1
    have hua := hu.2.trans (min_le_left _ _)
    apply mul_le_mul_of_nonneg_left _ hu0
    exact point j u hu0 hua ((div_le_iff₀ xx).mp (nj ▸ hu.1)) ((mul_le_mul_of_nonneg_right hu.2 xx.le).trans hu')
  have ih := intervalIntegral.integral_mono_on (μ:=volume) p01
    (hc.intervalIntegrable _ _) ((continuous_id.mul_const (W*P)).intervalIntegrable _ _) d
  simp only [intervalIntegral.integral_mul_const,id_eq,integral_id] at ih
  have hh := pow_le_pow_left₀ (mul_nonneg (p0.trans p01) xx.le) hu' 2
  have hll : p j*X=l := nj ▸ div_mul_cancel₀ _ xx.ne'
  have sq : ((p (j+1))^2-(p j)^2)*W≤h^2-l^2 := by
    nlinarith only [hh,congrArg (fun t:ℝ=>t^2) hll,congrArg (fun t:ℝ=>((p (j+1))^2-(p j)^2)*t) hx]
  exact ih.trans (by nlinarith only [mul_le_mul_of_nonneg_right sq hp])
end Borcea.ScaledDrift
