import Borcea.SeventeenTimeMesh
import Borcea.SeventeenWeightedCover

namespace Borcea.FiniteExclusions.SharpLog.Mesh
open BorceaVariance CentroidCover SignedCover FiniteCells MeasureTheory

def score (P : ℚ) (t : Band) (b : Box) (A h K : ℚ) : ℚ :=
  K^t.lo+Weighted.joint t P b+b.ah^2*(t.hi:ℚ)*meshIntegral t.lo A h K

theorem physical_score {m : ℕ} (t : Band) (b : Box) (hL : 2≤t.lo) (hLm : t.lo≤m) (hmH : m≤t.hi)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ}
    (ha : 0≤a) (hi : z i=(a:ℂ)) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (reg : (rootPoly z).derivative.eval (z i)≠0) (hunit : ∀j, ‖reciprocalFamily a ζ j‖≤1)
    {A h K P : ℚ} (hA0 : 0≤A) (hA : (A:ℝ)≤a^2*secondMoment (reciprocalFamily a ζ))
    (hh : (h:ℝ)≤2*a*(mean (reciprocalFamily a ζ)).re-a^2*secondMoment (reciprocalFamily a ζ))
    (hK : 0≤(K:ℝ)) (hK1 : (K:ℝ)<1) (hk : factorMean (reciprocalFamily a ζ) a 1 ≤ K)
    (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)))
    (hs : secondMoment (reciprocalFamily a ζ)≤1)
    (hM : ∏j,‖z j‖≤min (P:ℝ) (2*(b.ah:ℝ)))
    (hInt : 0≤meshIntegral t.lo A h K) :
    1≤(score P t b A h K:ℝ) := by
  let L := t.lo
  let H := t.hi
  let R := (b.rh:ℝ)
  let S := (b.sh:ℝ)
  let M := min (P:ℝ) (2*(b.ah:ℝ))
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hR : ‖mean q‖≤R := hb.2.2.2.1
  have hS : s≤S := hb.2.2.2.2.2
  change _≤M at hM
  have rem := mesh_remainder hL hLm hmH q hunit a hA0 hA hh hk (by exact_mod_cast hK1.le)
  have integ : 0 ≤ (meshIntegral L A h K:ℝ) := by exact_mod_cast hInt
  have num := mul_le_mul_of_nonneg_left rem (sq_nonneg a)
  have p := (pow_le_pow_left₀ ha hb.2.1 2)
  have big := mul_le_mul_of_nonneg_right p (mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) integ)
  have phys := direct_physical_integral_bound (by omega : 0<m) z i hi reg ζ hζ hk hM
  have sPow : (Real.sqrt s)^m ≤ S^(L/2) := by
    apply le_trans _ (pow_le_pow_left₀ hs0 hS (L/2))
    conv_rhs => rw [← Real.sq_sqrt hs0,← pow_mul]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs) (by omega)
  have rat : (m:ℝ)/((m:ℝ)+1)≤(H:ℝ)/((H:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (m:ℝ)≤H by exact_mod_cast hmH]
  have hm0 := (Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans hM
  have r0 := (norm_nonneg _).trans hR
  have mid := mul_le_mul rat
    (mul_le_mul (mul_le_mul_of_nonneg_left hR hm0) sPow (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg hm0 r0))
    (mul_nonneg (mul_nonneg hm0 (norm_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) _)) (by positivity)
  have ks := pow_le_pow_of_le_one hK hK1.le hLm
  change 1≤(K:ℝ)^m+_*(M*‖mean q‖*(Real.sqrt s)^m)+_ at phys
  simp only [score,Weighted.joint,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_natCast,Rat.cast_min,Rat.cast_ofNat,Rat.cast_one]
  change 1≤(K:ℝ)^L+((H:ℝ)/((H:ℝ)+1))*M*R*S^(L/2)+(b.ah:ℝ)^2*H*(meshIntegral L A h K:ℝ)
  dsimp only [L,H] at num big mid ks ⊢
  linarith only [phys,num,big,mid,ks]

end Borcea.FiniteExclusions.SharpLog.Mesh
