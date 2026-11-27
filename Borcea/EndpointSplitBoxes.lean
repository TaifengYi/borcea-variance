import Borcea.EndpointProfileBoxes
import Borcea.EndpointSplitCost
import Borcea.EndpointJointSharp

namespace Borcea.EndpointProfile
open BorceaVariance MeasureTheory

def radialRatio (b : Box) (dry : Bool) : ℚ :=
  if dry then min (1/4) ((1/20)/(b.al*b.sl)) else 1/4

def sharpDrift (b : Box) (dry : Bool) : ℚ := (1-radialRatio b dry)-2*b.ah*b.uh

def sharpCore (b : Box) (dry : Bool) : ℚ := min (if dry then 19/20 else 104/125) (core b)

def enhancedAccepts (b : Box) : Bool :=
  decide (0<b.al ∧ 0<b.sl ∧ b.sl≤b.sh ∧ 0≤b.uh ∧ b.al≤b.ah ∧
    (b.sh*(1+b.ah)^2<1 ∨ b.uh < lower b ∨ ∀ d : Bool,
      1/(1+mass b*lower b/32)^32 + sharpCore b d + analyticPrice (mass b) (lower b) (sharpDrift b d)/b.sl < 1))

theorem enhanced_excludes {m : ℕ} (hm : 299≤m) {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hdev : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4)
    (b : Box) (hb : enhancedAccepts b = true)
    (hfit : let q := reciprocalFamily a ζ; let s := secondMoment q
      fits b a s ((1-factorMean q a 1)/(a^2*s))) : False := by
  simp only [enhancedAccepts,decide_eq_true_eq] at hb
  obtain ⟨bal,bsl,bsh,buh,bah,ok⟩ := hb
  obtain ⟨hphysical,hlow,hY,hfirst,hcenter⟩ := box_estimates hm v ζ hζ hdev b ⟨bal,bsl,bsh,buh,bah⟩ hfit
  rcases ok with bad | bad | ok
  · exact hphysical (.inl bad)
  · exact hphysical (.inr bad)
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let y := a^2*s
  let Y := (m:ℝ)*y
  let J := jointProduct (fun k => z (i.succAbove k)) q
  let E := ‖(a:ℂ)*mean q*J‖
  have hm0 : 0<m := by omega
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  obtain ⟨al,ah,sl,sh,ul,uh⟩ := hfit
  have s0 : 0<(b.sl:ℝ) := by exact_mod_cast bsl
  have u0 : 0≤(b.uh:ℝ) := by exact_mod_cast buh
  have hap := v.radius_pos
  have hs : 0 < s := s0.trans_le sl
  have hy : 0 < y := mul_pos (sq_pos_of_pos hap) hs
  have hupper := (div_le_iff₀ hy).mp uh
  have hlg : 0<lower b := (one_div_pos.mpr (by linarith : 0<8*b.ah+4)).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hT : 0<mass b := by dsimp [mass]; positivity
  let ω := (∑ j,|‖z j‖-1|)/((m:ℝ)+1)
  let M := ∏ j, ‖z j‖
  let dry : Bool := decide (ω ≤ 1/20)
  let d := radialRatio b dry
  have a0 : 0<(b.al:ℝ) := by exact_mod_cast bal
  have hbase : (b.al:ℝ)*b.sl ≤ a*s := mul_le_mul al sl s0.le hap.le
  have hdev' : ω ≤ (d:ℝ)*(a*s) := by
    dsimp only [d,radialRatio,dry]
    split_ifs with h
    · push_cast; rw [min_mul_of_nonneg _ _ (mul_nonneg hap.le hs.le)]
      apply le_min (by change _ ≤ a*s/4 at hdev; linarith)
      have hval : (1/20:ℝ) ≤ ((1/20)/((b.al:ℝ)*b.sl))*(a*s) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; linarith only [hbase]
      simp only [decide_eq_true_eq] at h
      exact h.trans hval
    · push_cast; change ω ≤ a*s/4 at hdev; linarith
  have hf (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hf).le
  have m0 : 0≤M := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hcore := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl M)
  have hC : E ≤ M*‖mean q‖ := hcore.trans (mul_le_of_le_one_right (mul_nonneg m0 (norm_nonneg _))
    (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs1)))
  have hc' : E ≤ (sharpCore b dry:ℝ) := by
    unfold sharpCore; rw [Rat.cast_min]; apply le_min _ hcenter
    dsimp only [dry]
    split_ifs with h
    · have hδ := v.joint_deficit_gt_twentieth hm ζ hζ
      change 1/20 < 1-M*‖mean q‖ at hδ
      push_cast; linarith only [hδ,hC]
    · have hwet : (1/20:ℝ) ≤ ω := (le_of_lt (by simpa only [decide_eq_true_eq,not_le] using h))
      have hrad := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖)
        (fun j => norm_nonneg _) v.total
      push_cast at hrad
      change M^2 ≤ Real.exp (-((m:ℝ)+1)*ω^2/2) at hrad
      have harg : 3/8 ≤ ((m:ℝ)+1)*ω^2/2 := by
        nlinarith only [mul_le_mul (show (300:ℝ)≤(m:ℝ)+1 by linarith)
          (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/20) hwet 2) (by norm_num) (by positivity)]
      have hl : (185/128:ℝ) ≤ Real.exp (((m:ℝ)+1)*ω^2/2) := by
        have he := Real.quadratic_le_exp_of_nonneg (show 0≤((m:ℝ)+1)*ω^2/2 by positivity)
        nlinarith only [he,harg,sq_nonneg (((m:ℝ)+1)*ω^2/2-3/8)]
      rw [show -((m:ℝ)+1)*ω^2/2 = -(((m:ℝ)+1)*ω^2/2) by ring,Real.exp_neg,
        ←one_div,le_div_iff₀ (Real.exp_pos _)] at hrad
      have hM : M ≤ 104/125 := by
        nlinarith only [hrad,mul_le_mul_of_nonneg_left hl (sq_nonneg M),sq_nonneg (M-104/125)]
      have hM' := mul_le_of_le_one_right m0 (QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1)
      push_cast; linarith only [hM,hM',hC]
  have hok' := ok dry
  have hrmd : a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤
      (analyticPrice (mass b) (lower b) (sharpDrift b dry)/b.sl:ℚ) := by
    let p := sharpDrift b dry
    let L := lower b
    let f := fun t : ℝ => Y*t*Real.exp (-(Y*(99/100)*t*max (L:ℝ) ((p:ℝ)-t/2)))
    have point t (ht : t∈Set.Icc (0:ℝ) 1) : ((b.sl:ℝ)*a^2)*(t*directMajorant q a t) ≤ f t := by
      have hh := v.radial_profile hm ζ hζ hdev' ah hlow hupper (Rat.cast_nonneg.mpr hlg.le) u0 ht
      have hs' := mul_le_mul_of_nonneg_right sl (mul_nonneg hmp.le (sq_nonneg a))
      have ht0 := ht.1
      change directMajorant q a t ≤ (m:ℝ)*Real.exp _ at hh
      let e := Real.exp (-((m:ℝ)*a^2*s*(99/100)*t*max (L:ℝ) ((1-(d:ℝ))-2*(b.ah:ℝ)*(b.uh:ℝ)-t/2)))
      change directMajorant q a t ≤ (m:ℝ)*e at hh
      have fe : f t = ((m:ℝ)*a^2*s)*t*e := by
        dsimp only [f,Y,y,p,sharpDrift,d,L,e]; push_cast; ring_nf
      rw [fe]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(b.sl:ℝ)*a^2*t by positivity),
        mul_le_mul_of_nonneg_right hs' (mul_nonneg ht0 (show 0≤e by dsimp [e]; positivity))]
    have hh := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
      (by exact (by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => ((b.sl:ℝ)*a^2)*(t*directMajorant q a t))).intervalIntegrable _ _)
      (by exact (by dsimp [f]; fun_prop : Continuous f).intervalIntegrable _ _) point
    rw [intervalIntegral.integral_const_mul] at hh
    have he := analytic_bound (mass b) (lower b) (sharpDrift b dry) hT hlg Y hY
    change (∫ t in (0:ℝ)..1,f t) ≤ _ at he
    push_cast
    apply (le_div_iff₀ s0).mpr
    nlinarith only [hh,he]
  have hh := direct_integral_test hm0 q a J (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    (le_refl (factorMean q a 1)) (le_refl E)
  push_cast at hh
  have hmul := mul_le_of_le_one_left (show 0≤E from norm_nonneg _)
    (show (m:ℝ)/((m:ℝ)+1)≤1 from (div_le_one (by positivity)).mpr (by linarith))
  have hok : ((1/(1+mass b*lower b/32)^32:ℚ):ℝ)+(sharpCore b dry:ℝ)+
    ((analyticPrice (mass b) (lower b) (sharpDrift b dry)/b.sl:ℚ):ℝ)<1 := by exact_mod_cast hok'
  linarith only [hok,hh,hfirst,hc',hrmd,hmul]

end Borcea.EndpointProfile
