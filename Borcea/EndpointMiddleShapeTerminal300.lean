import Borcea.EndpointMiddleShapePlanes

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory Set

private def left (j : Fin 6) : ℚ :=
  if j.val=0 then 9/4 else if j.val=1 then 12/5 else if j.val=2 then 5/2
  else if j.val=3 then 11/4 else if j.val=4 then 16/5 else 4
private def right (j : Fin 6) : ℚ :=
  if j.val=0 then 12/5 else if j.val=1 then 5/2 else if j.val=2 then 11/4
  else if j.val=3 then 16/5 else if j.val=4 then 4 else 6
private def grids : Fin 6 → ℕ := ![64,64,32,32,32,32]
private def lower (k : Fin 5) : ℚ := (5+(k:ℕ))/10
private def upper (k : Fin 5) : ℚ := (6+(k:ℕ))/10
private def terminalPlane : Fin 6 → Fin 5 → ℚ × ℚ :=
  ![![(-644/1000,116/100), (-846/1000,148/100), (-1090/1000,196/100), (-1423/1000,284/100), (-1880/1000,402/100)], ![(-647/1000,120/100), (-846/1000,152/100), (-1094/1000,202/100), (-1421/1000,288/100), (-1891/1000,405/100)], ![(-619/1000,129/100), (-805/1000,163/100), (-1037/1000,216/100), (-1334/1000,298/100), (-1768/1000,407/100)], ![(-621/1000,144/100), (-808/1000,181/100), (-1038/1000,239/100), (-1335/1000,317/100), (-1769/1000,413/100)], ![(-618/1000,166/100), (-807/1000,208/100), (-1038/1000,269/100), (-1336/1000,338/100), (-1768/1000,423/100)], ![(-620/1000,212/100), (-808/1000,259/100), (-1038/1000,309/100), (-1335/1000,364/100), (-1769/1000,441/100)]]

/-- All thirty support planes use rational arithmetic on closed radial bins. -/
private def checkedRow (r : Fin 6) : Prop := ∀k : Fin 5,
  let p := terminalPlane r k
  Accepted (grids r) (right r) (lower k) (upper k) p.1 p.2 ∧
    p.1+p.2/left r≤ -(1/12) ∧ p.2/left r≤2
private instance (r : Fin 6) : Decidable (checkedRow r) := by unfold checkedRow; infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem checked : ∀r, checkedRow r := by decide +kernel

private theorem radius_band {a : ℝ} (ha : 9/4≤a) (hA : a≤6) :
    ∃r : Fin 6,(left r:ℝ)≤a ∧ a≤right r := by
  by_cases h1 : a≤12/5
  · exact ⟨0,by norm_num [left]; exact ha,by norm_num [right]; exact h1⟩
  by_cases h2 : a≤5/2
  · exact ⟨1,by norm_num [left]; linarith only [h1],by norm_num [right]; exact h2⟩
  by_cases h3 : a≤11/4
  · exact ⟨2,by norm_num [left]; linarith only [h2],by norm_num [right]; exact h3⟩
  by_cases h4 : a≤16/5
  · exact ⟨3,by norm_num [left]; linarith only [h3],by norm_num [right]; exact h4⟩
  by_cases h5 : a≤4
  · exact ⟨4,by norm_num [left]; linarith only [h4],by norm_num [right]; exact h5⟩
  exact ⟨5,by norm_num [left]; linarith only [h5],by norm_num [right]; exact hA⟩

private theorem time_band {t : ℝ} (ht : 1/2≤t) (hh : t≤1) :
    ∃k : Fin 5,(lower k:ℝ)≤t ∧ t≤upper k := by
  by_cases h1 : t≤3/5
  · exact ⟨0,by norm_num [lower]; linarith only [ht],by norm_num [upper]; linarith only [h1]⟩
  by_cases h2 : t≤7/10
  · exact ⟨1,by norm_num [lower]; linarith only [h1],by norm_num [upper]; linarith only [h2]⟩
  by_cases h3 : t≤4/5
  · exact ⟨2,by norm_num [lower]; linarith only [h2],by norm_num [upper]; linarith only [h3]⟩
  by_cases h4 : t≤9/10
  · exact ⟨3,by norm_num [lower]; linarith only [h3],by norm_num [upper]; linarith only [h4]⟩
  exact ⟨4,by norm_num [lower]; linarith only [h4],by norm_num [upper]; linarith only [hh]⟩

/-- From degree 300, every normalized mark from 2.25 through 6 has
exponentially decaying full and deleted products on the terminal half of its
marked segment, independent of the first and angular reciprocal moments. -/
theorem terminal_half_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) {t : ℝ} (ht : 1/2≤t) (hh : t≤1) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a t‖≤Real.exp (-(m:ℝ)/12) ∧
    directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp (-(m:ℝ)/16) := by
  obtain ⟨r,hrl,hrr⟩ := radius_band ha hA
  obtain ⟨k,hkl,hkr⟩ := time_band ht hh
  let p := terminalPlane r k
  have hRow := checked r k
  change Accepted (grids r) (right r) (lower k) (upper k) p.1 p.2 ∧
    p.1+p.2/left r≤ -(1/12) ∧ p.2/left r≤2 at hRow
  obtain ⟨good,e,β⟩ := hRow
  have gl : ∀i,0<grids i := by decide +kernel
  have ll : ∀i,0<left i := by decide +kernel
  have lt0 : ∀i,0≤lower i := by decide +kernel
  have ut1 : ∀i,upper i≤1 := by decide +kernel
  have h := physical_plane (by omega : 0<m) (gl r) v ζ hζ good hrr
    (Rat.cast_nonneg.mpr (lt0 k)) hkl hkr (by exact_mod_cast ut1 k)
  have hβ : (0:ℝ)≤p.2 := Rat.cast_nonneg.mpr good.2.1
  have hcost := div_le_div_of_nonneg_left hβ (Rat.cast_pos.mpr (ll r)) hrl
  have he : (p.1:ℝ)+(p.2:ℝ)/a≤ -(1/12) := by
    have e' := Rat.cast_le (K:=ℝ) |>.mpr e
    push_cast at e'
    linarith only [e',hcost]
  have hβ2 : (p.2:ℝ)/a≤2 := hcost.trans (by exact_mod_cast β)
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  constructor
  · apply h.1.trans (Real.exp_le_exp.mpr _)
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)]
  · apply h.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤(m:ℝ)-1 by linarith only [hmR]),hβ2,hmR]

end Borcea.EndpointShape
