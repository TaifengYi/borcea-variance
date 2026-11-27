import Borcea.EndpointArchiveNarrowWindows
import Borcea.EndpointArchiveFour
import Borcea.EndpointArchiveSymbols.Counts2To14
import Borcea.EndpointExteriorDriftMoments

namespace Borcea.ArchiveSymbol

private theorem receipts14 {p : ℕ} (hp : 2≤p) (ht : p≤14) :
    Window.SymbolReceipt p (numericRow p) := by
  have bank : (List.range' 2 13).all (fun j =>
      decide ((Counts2To14.row j).radiusUnits=(numericRow j).radiusUnits ∧
        (Counts2To14.row j).centerUnits=(numericRow j).centerUnits))=true := by decide +kernel
  have h := List.all_eq_true.mp bank p (List.mem_range'_1.mpr ⟨hp,by omega⟩)
  exact ⟨_,Counts2To14.checked hp ht,of_decide_eq_true h⟩

theorem universal_drift {n : ℕ} (hn : 2≤n) {z : Fin n→ℂ} {i : Fin n} {a : ℝ}
    (V : EndpointViolation z i a) (ha6 : 6≤a) :
    ((rootPoly z).derivative.roots.map (fun q => (((a:ℂ)-q)⁻¹).re)).sum*a/(n:ℝ)≤2 := by
  let M := ((rootPoly z).derivative.roots.map (fun q => (((a:ℂ)-q)⁻¹).re)).sum
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hsep (q : ℂ) (hq : (rootPoly z).derivative.eval q=0) : 1≤dist (a:ℂ) q := by
    rw [←V.mark_eq]; exact (V.outside q hq).le
  have hd := (exterior_signed_moment_bounds hn z ha6 V.total hsep).2.1
  change M/(((n:ℝ)-1)/a)≤2 at hd
  have hK : 0<((n:ℝ)-1)/a := div_pos (by linarith) V.radius_pos
  have hm := (div_le_iff₀ hK).mp hd
  change M*a/(n:ℝ)≤2
  rw [div_le_iff₀ (by linarith : 0<(n:ℝ))]
  calc
    _ ≤ (2*(((n:ℝ)-1)/a))*a := mul_le_mul_of_nonneg_right hm V.radius_pos.le
    _ = 2*((n:ℝ)-1) := by field_simp
    _ ≤ _ := by linarith

theorem exp_le_milli {a : ℝ} (ha : 11≤a) : Real.exp (1-a)≤((1/1000:ℚ):ℝ) := by
  rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
  push_cast
  have hx := Real.sum_le_exp_of_nonneg (x:=(10:ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hx
  exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [hx] : (1000:ℝ)≤Real.exp 10).trans
    (Real.exp_le_exp.mpr (by linarith only [ha] : 10≤a-1)))

end Borcea.ArchiveSymbol

namespace Borcea
open ArchiveSymbol

/-- The signed-collision obstruction rules out every ratio up to twelve once
the degree is at least 300. The signed drift uses its universal bound here. -/
theorem EndpointViolation.exterior_ratio_gt_twelve_300 {n : ℕ} (hn : 300≤n)
    {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : 12<(n:ℝ)/a := by
  by_contra! hk
  have ha := V.radius_pos
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  have hna := (div_le_iff₀ ha).mp hk
  have ha11 : 11≤a := by linarith only [hna,hN]
  have h6 : 6≤a := by linarith
  have hK := V.exterior_ratio_gt_twenty_two_fifths_300 hn
  have hlow := (lt_div_iff₀ ha).mp hK
  have hy : 1/a≤((n:ℝ)/a)/300 := by
    rw [div_le_div_iff₀ ha (by norm_num)]
    field_simp
    linarith
  obtain ⟨w,hw,h1,h2,h3,h4,h5⟩ := NarrowWindows.cover hK.le hk (by positivity) hy
  apply Window.exclude numericRow (1/1000) (fun p hp _ h => receipts14 hp (hw.count_le h)) hw.check
    hn V h6 (Or.inr ⟨hlow.le,hw.tau⟩) h1 h2 h3 h4 _ (exp_le_milli ha11)
  rw [h5]
  change _≤2
  exact universal_drift (by omega) V h6

end Borcea
