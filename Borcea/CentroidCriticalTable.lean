import Borcea.CentroidCriticalCover
import Borcea.CriticalRayUniformCoeffs

namespace Borcea.FiniteExclusions.CriticalCover
open CriticalRayCertificate

def bandIndex (i : ℕ) : Fin 160 := ⟨min (i-32) 159, by omega⟩

def rayValue (b : Box) (j : Fin 160) (side : Fin 2) : ℚ :=
  let p := Uniform.coeff j side
  p.C+min (p.c₁*b.al) (p.c₁*b.ah)+min (p.c₂*b.sl) (p.c₂*b.sh)-p.L*(101/100)

def pairValue (b : Box) (j : ℕ) : ℚ := max (rayValue b (bandIndex j) 0) (rayValue b (bandIndex j) 1)

def minRun (f : ℕ→ℚ) (first : ℕ) : ℕ→ℚ
  | 0 => f first
  | k+1 => min (minRun f first k) (f (first+k+1))

private theorem minRun_le (f : ℕ→ℚ) {first j k : ℕ} (lo : first≤j) (hi : j≤first+k) :
    minRun f first k ≤ f j := by
  induction k with
  | zero =>
    have hj : j=first := by omega
    rw [hj]
    exact le_rfl
  | succ k ih =>
    by_cases h : j≤first+k
    · exact (min_le_left _ _).trans (ih h)
    · have hj : j=first+k+1 := by omega
      exact hj ▸ min_le_right _ _

def sharedFloor (b : Box) : ℚ :=
  if 1/4≤b.al ∧ b.ah≤3/2 ∧ b.ah-b.al≤1/16 then
    let l := ⌊128*b.al⌋.toNat
    let h := ⌊128*b.ah⌋.toNat
    minRun (pairValue b) l (h-l)
  else -1

private theorem interval_product {c a l h : ℝ} (lo : l≤a) (hi : a≤h) :
    min (c*l) (c*h)≤c*a := by
  rcases le_total 0 c with p|p
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo p)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi p)

theorem sharedFloor_sound {a r s u : ℝ} (b : Box) (hb : b.Contains a r s)
    (neg : -1≤u)
    (planes : ∀ (j : Fin 160) (side : Fin 2), (32+(j.val:ℝ))/128≤a → a≤(33+(j.val:ℝ))/128 →
      let p := Uniform.coeff j side
      (p.C:ℝ)+p.c₁*a+p.c₂*s-p.L*(101/100)≤u) : (sharedFloor b:ℝ)≤u := by
  unfold sharedFloor
  split_ifs with valid
  · obtain ⟨a0,a1,width⟩ := valid
    let l := ⌊128*b.al⌋.toNat
    let h := ⌊128*b.ah⌋.toNat
    let j := ⌊128*a⌋.toNat
    have ll : l≤j := by
      have hl := Int.floor_le_floor (mul_le_mul_of_nonneg_left hb.1 (by norm_num : (0:ℝ)≤128))
      rw [show 128*(b.al:ℝ)=((128*b.al:ℚ):ℝ) by push_cast; ring,Rat.floor_cast] at hl
      exact Int.toNat_le_toNat hl
    have hh : j≤h := by
      have hr := Int.floor_le_floor (mul_le_mul_of_nonneg_left hb.2.1 (by norm_num : (0:ℝ)≤128))
      rw [show 128*(b.ah:ℝ)=((128*b.ah:ℚ):ℝ) by push_cast; ring,Rat.floor_cast] at hr
      exact Int.toNat_le_toNat hr
    have left : (1/4:ℝ)≤a := (show (1/4:ℝ)≤(b.al:ℝ) by simpa using (Rat.cast_le (K:=ℝ)).mpr a0).trans hb.1
    have right : a≤(3/2:ℝ) := hb.2.1.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr a1)
    have floorPos : 0≤⌊128*a⌋ := Int.floor_nonneg.mpr (by linarith)
    have je : (j:ℝ)=(⌊128*a⌋:ℝ) := by
      dsimp [j]
      exact_mod_cast Int.toNat_of_nonneg floorPos
    have jlow : (j:ℝ)≤128*a := je.trans_le (Int.floor_le _)
    have jhigh : 128*a<(j:ℝ)+1 := by rw [je]; exact Int.lt_floor_add_one _
    have lowerN : 32≤j := by
      by_contra! k
      have n : j≤31 := by omega
      have z : (j:ℝ)≤31 := by exact_mod_cast n
      linarith
    have hiN : j≤192 := by exact_mod_cast (show (j:ℝ)≤192 by linarith)
    have indlo : (32+((bandIndex j).val:ℝ))/128≤a := by
      have g : 32+(bandIndex j).val≤j := by dsimp [bandIndex]; omega
      have n : (32:ℝ)+(bandIndex j).val≤j := by exact_mod_cast g
      linarith
    have indhi : a≤(33+((bandIndex j).val:ℝ))/128 := by
      by_cases hj : j=192
      · norm_num [hj,bandIndex]
        linarith
      · have g : j+1=33+(bandIndex j).val := by dsimp [bandIndex]; omega
        have n : (j:ℝ)+1=33+(bandIndex j).val := by exact_mod_cast g
        linarith
    have val (side : Fin 2) : (rayValue b (bandIndex j) side:ℝ)≤u := by
      let p := Uniform.coeff (bandIndex j) side
      have src := planes (bandIndex j) side indlo indhi
      change (p.C:ℝ)+p.c₁*a+p.c₂*s-p.L*(101/100)≤u at src
      unfold rayValue
      push_cast
      change (p.C:ℝ)+min (_*_) (_*_)+min (_*_) (_*_)-_*(101/100)≤u
      linarith only [src,interval_product (c:=(p.c₁:ℝ)) hb.1 hb.2.1,
        interval_product (c:=(p.c₂:ℝ)) hb.2.2.2.2.1 hb.2.2.2.2.2]
    apply (Rat.cast_le.mpr (minRun_le (pairValue b) ll (show j≤l+(h-l) by omega))).trans
    simpa only [pairValue,Rat.cast_max,max_le_iff] using And.intro (val 0) (val 1)
  · simpa using neg

end Borcea.FiniteExclusions.CriticalCover
