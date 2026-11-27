import Borcea.EndpointBridgeFockBounded
import Borcea.EndpointTenthSignedPrimitive

namespace Borcea.CompactFock
open BorceaVariance MeasureTheory Set SmallMassGrid

noncomputable def signedTerm {m : ℕ} (z : Fin (m+1)→ℂ) (a : ℝ) (μ : ℂ) (t : ℝ) :=
  let x : ℂ := ((a*(1-t):ℝ):ℂ)
  ‖(rootPoly z).derivative.eval x-(m:ℂ)*μ*(rootPoly z).eval x‖/((m:ℝ)+1)

theorem signed_prefix_lower {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l A N U : ℚ} (hl0 : 0≤(l:ℝ)) (hℓ : (l:ℝ)≤a) (ha : 1/10≤a) (hA : a≤A)
    (hA1 : (A:ℝ)≤1/5) (hN : 0<(N:ℝ)) (hn : (N:ℝ)≤‖(rootPoly z).derivative.eval (z i)‖)
    (hU : (m:ℝ)*a^2≤U) (hu : U≤16) {k : ℕ} (hk : k≤128) :
    1 ≤ signedTerm z a (mean (reciprocalFamily a ζ)) (node k) +
      (U:ℝ)*((∑j ∈ Finset.range k,stepFrom l A N U j:ℚ):ℝ) := by
  let H := (node k:ℝ)
  let q := reciprocalFamily a ζ
  have hmp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hp := v.shifted_primitive_signed (by omega : 0<m) ζ hζ (a*H)
  dsimp only at hp
  rw [show a-a*H=a*(1-H) by ring] at hp
  have hD (t : ℝ) : directMajorant q (a*H) t=directMajorant q a (H*t) := by
    simp only [directMajorant,Complex.ofReal_mul,mul_assoc]
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun t:ℝ=>t*directMajorant q a t) H
  simp only [smul_eq_mul,mul_one,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at hs
  have hg := prefix_majorant hm v ζ hζ hl0 hℓ ha hA hA1 hN hn hU hu hk
  have hi : 0≤∫t in (0:ℝ)..H,t*(directMajorant q a t/(m:ℝ)) := by
    apply intervalIntegral.integral_nonneg (by dsimp [H,node]; positivity)
    intro t ht
    exact mul_nonneg ht.1 (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hmp.le)
  have hh := mul_le_mul hU hg hi ((by positivity : 0≤(m:ℝ)*a^2).trans hU)
  change 1≤signedTerm z a (mean q) H+(a*H)^2*(∫ t in (0:ℝ)..1,t*directMajorant q (a*H) t) at hp
  apply hp.trans (add_le_add le_rfl _)
  apply le_trans _ hh
  change _ ≤ (m:ℝ)*a^2*(∫t in (0:ℝ)..H,t*(directMajorant q a t/(m:ℝ)))
  simp only [hD,←mul_div_assoc,intervalIntegral.integral_div,←hs]
  field_simp
  <;> ring_nf
  <;> rfl

end Borcea.CompactFock
