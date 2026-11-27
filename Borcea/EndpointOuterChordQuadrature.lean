import Borcea.EndpointOuterChordGrid
import Borcea.EndpointCompactDirectCells

namespace Borcea.OuterChord
open BorceaVariance MeasureTheory Set

/-- Integrate on the physical interval, with sampling points in the scaled variable B t. -/
theorem clipped_quadrature {K : ℕ} (P U : ℕ→ℝ) (F : ℝ→ℝ) (cont : Continuous F)
    {B : ℝ} (bp : 0<B) (zero : P 0=0) (last : B≤P K)
    (pos : ∀j, 0≤P j) (mono : ∀j<K, P j≤P (j+1)) (non : ∀j<K,0≤U j)
    (bound : ∀j<K,∀t∈Icc (0:ℝ) 1, P j≤B*t → B*t≤P (j+1) → F t≤B^2*U j) :
    (∫t in (0:ℝ)..1,t*F t) ≤ ∑j∈Finset.range K,(P (j+1)^2-P j^2)/2*U j := by
  let T (j : ℕ) := min 1 (P j/B)
  have tn j : 0≤T j := le_min zero_le_one (div_nonneg (pos j) bp.le)
  have ti j (hj : j<K) : T j≤T (j+1) :=
    min_le_min_left _ (div_le_div_of_nonneg_right (mono j hj) bp.le)
  have int := intervalIntegral.sum_integral_adjacent_intervals (a:=T) (n:=K) (μ:=volume)
    (f:=fun t:ℝ=>t*F t) (fun j _=>(continuous_id.mul cont).intervalIntegrable _ _)
  have t0 : T 0=0 := by simp [T,zero]
  have tK : T K=1 := min_eq_left ((le_div_iff₀ bp).mpr (by simpa using last))
  rw [t0,tK] at int
  rw [←int]
  apply Finset.sum_le_sum
  intro j hj
  have idx := Finset.mem_range.mp hj
  have v := mono j idx
  have uu := non j idx
  have area : 0≤P (j+1)^2-P j^2 := sub_nonneg.mpr (pow_le_pow_left₀ (pos _) v 2)
  by_cases cut : B≤P j
  · have h0 : T j=1 := min_eq_left ((le_div_iff₀ bp).mpr (by simpa using cut))
    have h1 : T (j+1)=1 := min_eq_left ((le_div_iff₀ bp).mpr (by simpa using cut.trans v))
    rw [h0,h1,intervalIntegral.integral_same]
    exact mul_nonneg (div_nonneg area (by norm_num)) uu
  have h0 : T j=P j/B := min_eq_right ((div_le_one bp).mpr (le_of_not_ge cut))
  have h1 : T (j+1)≤P (j+1)/B := min_le_right _ _
  have inte := intervalIntegral.integral_mono_on (μ:=volume) (ti j idx)
    ((continuous_id.mul cont).intervalIntegrable _ _)
    ((continuous_id.mul_const (B^2*U j)).intervalIntegrable _ _)
    (fun t ht => by
      have nn := (tn j).trans ht.1
      apply mul_le_mul_of_nonneg_left _ nn
      apply bound j idx t ⟨nn,ht.2.trans (min_le_left _ _)⟩
      · have low := (div_le_iff₀ bp).mp (h0 ▸ ht.1)
        linarith only [low,mul_comm t B]
      · have high := (le_div_iff₀ bp).mp (ht.2.trans h1)
        linarith only [high,mul_comm t B])
  simp only [intervalIntegral.integral_mul_const,id_eq,integral_id] at inte
  have hlower : T j*B=P j := by rw [h0,div_mul_cancel₀ _ bp.ne']
  have hupper : (T (j+1)*B)^2≤P (j+1)^2 := pow_le_pow_left₀
    (mul_nonneg (tn _) bp.le) ((le_div_iff₀ bp).mp h1) 2
  have widths := sub_le_sub hupper (le_of_eq (congrArg (fun x:ℝ=>x^2) hlower).symm)
  apply inte.trans
  nlinarith only [mul_le_mul_of_nonneg_right widths uu]

end Borcea.OuterChord