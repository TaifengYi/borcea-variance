import Borcea.EndpointProfilePanels
import Borcea.EndpointSmallMarkQuadrature
import Borcea.EndpointSignedCoreRadius

namespace Borcea.EndpointProfile
open BorceaVariance MeasureTheory

structure Box where
  al : ℚ
  ah : ℚ
  sl : ℚ
  sh : ℚ
  ul : ℚ
  uh : ℚ
  deriving DecidableEq

def lower (b : Box) : ℚ := max b.ul (max (1/(8*b.ah+4))
  ((1-(1+b.sh)/2-b.ah*b.sh/8)/(b.ah^2*b.sh)))
def mass (b : Box) : ℚ := 299*b.al^2*b.sl
def drift (b : Box) : ℚ := 3/4-2*b.ah*b.uh
def productCap (b : Box) : ℚ := min ((11/4)*b.ah/(1+b.al+b.al^2/2)) ((68/25)*b.ah/(1+b.al/64)^64)
def core (b : Box) : ℚ := min (99/100) (min (b.ah+1/(300*b.al)+1/299) (productCap b*
  min 1 ((5/4)*b.ah*b.sh+2*b.uh*b.ah^2*b.sh)*b.sh^149))

def accepts (b : Box) : Bool :=
  decide (0<b.al ∧ 0<b.sl ∧ b.sl≤b.sh ∧ 0≤b.uh ∧ b.al≤b.ah ∧
    (b.sh*(1+b.ah)^2<1 ∨ b.uh < lower b ∨
      1/(1+mass b*lower b/32)^32 + core b + integralPrice (mass b) (lower b) (drift b)/b.sl < 1))

def fits (b : Box) (a s u : ℝ) : Prop :=
  (b.al:ℝ)≤a ∧ a≤b.ah ∧ (b.sl:ℝ)≤s ∧ s≤b.sh ∧ (b.ul:ℝ)≤u ∧ u≤b.uh

theorem box_estimates {m : ℕ} (hm : 299≤m) {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hdev : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4)
    (b : Box) (hb : 0<b.al ∧ 0<b.sl ∧ b.sl≤b.sh ∧ 0≤b.uh ∧ b.al≤b.ah)
    (hfit : let q := reciprocalFamily a ζ; let s := secondMoment q
      fits b a s ((1-factorMean q a 1)/(a^2*s))) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    let y := a^2*s
    ¬(b.sh*(1+b.ah)^2<1 ∨ b.uh < lower b) ∧
    (lower b:ℝ)*y ≤ 1-factorMean q a 1 ∧
    (mass b:ℝ) ≤ (m:ℝ)*y ∧
    (factorMean q a 1)^m ≤ (1/(1+mass b*lower b/32)^32:ℚ) ∧
    ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ (core b:ℝ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let y := a^2*s
  let Y := (m:ℝ)*y
  let g := 1-factorMean q a 1
  let M := ∏ j,‖z j‖
  have hm0 : 0<m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hap := v.radius_pos
  obtain ⟨al,ah,sl,sh,ul,uh⟩ := hfit
  change (b.sl:ℝ) ≤ s at sl
  change s ≤ (b.sh:ℝ) at sh
  change (b.ul:ℝ) ≤ g/y at ul
  change g/y ≤ (b.uh:ℝ) at uh
  obtain ⟨bal,bsl,bsh,buh,bah⟩ := hb
  have a0 : 0<(b.al:ℝ) := by exact_mod_cast bal
  have s0 : 0<(b.sl:ℝ) := by exact_mod_cast bsl
  have u0 : 0≤(b.uh:ℝ) := by exact_mod_cast buh
  have hs : 0<s := s0.trans_le sl
  have hy : 0<y := mul_pos (sq_pos_of_pos hap) hs
  have hA := hap.trans_le ah
  have hS := hs.trans_le sh
  have hlower := (le_div_iff₀ hy).mp ul
  have hupper := (div_le_iff₀ hy).mp uh
  have hgap := v.factor_gap_of_small_deviation hm0 ζ hζ hdev
  change y ≤ (8*a+4)*g at hgap
  have hgp : 0<g := pos_of_mul_pos_right (hy.trans_le hgap) (by positivity)
  have hAy : y ≤ (b.ah:ℝ)^2*b.sh := mul_le_mul (pow_le_pow_left₀ hap.le ah 2) sh hs.le (sq_nonneg _)
  have hAs := mul_le_mul ah sh hs.le hA.le
  have hK := v.factor_le_root_mass_radial hm0 ζ hζ
  change factorMean q a 1 ≤ Real.sqrt s+_ at hK
  change _ ≤ a*s/4 at hdev
  have hroot : Real.sqrt s ≤ (1+(b.sh:ℝ))/2 := by
    nlinarith only [Real.sq_sqrt hs.le,sh,sq_nonneg (Real.sqrt s-1)]
  have hlow : (lower b:ℝ)*y ≤ g := by
    unfold lower; push_cast
    rw [max_mul_of_nonneg _ _ hy.le,max_mul_of_nonneg _ _ hy.le]
    apply max_le hlower
    apply max_le
    · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right ah hgp.le
      nlinarith only [hgap,h]
    · let e := (1-(1+(b.sh:ℝ))/2-(b.ah:ℝ)*b.sh/8)
      have he : e ≤ g := by
        dsimp only [e,g]
        linarith only [hK,hroot,hdev,hAs]
      by_cases e0 : 0 ≤ e
      · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
        exact mul_le_mul he hAy hy.le hgp.le
      · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
          (le_of_not_ge e0) (by positivity)) hy.le).trans hgp.le
  have hlg : 0<lower b := (one_div_pos.mpr (by linarith : 0<8*b.ah+4)).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hT : 0<mass b := by dsimp [mass]; positivity
  have hY : (mass b:ℝ) ≤ Y := by
    dsimp only [mass,Y,y]; push_cast
    nlinarith only [mul_le_mul (mul_le_mul hmR (pow_le_pow_left₀ a0.le al 2)
      (sq_nonneg _) hmp.le) sl s0.le (mul_nonneg hmp.le (sq_nonneg a))]
  have hphysical : ¬(b.sh*(1+b.ah)^2<1 ∨ b.uh < lower b) := by
    rintro (bad | bad)
    · have hf : 1/(1+a)^2 ≤ s := by
        have h := v.floor; rw [←hζ,v.mark_eq] at h
        simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
          Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
      have hbs : (b.sh:ℝ)*(1+b.ah)^2 < 1 := by exact_mod_cast bad
      have h := mul_le_mul sh (pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith : 1+a≤1+(b.ah:ℝ)) 2)
        (sq_nonneg _) hS.le
      nlinarith only [h,hbs,(div_le_iff₀ (by positivity : 0<(1+a)^2)).mp hf]
    · exact (not_lt_of_ge (le_trans hlow hupper)) (mul_lt_mul_of_pos_right (Rat.cast_lt.mpr bad) hy)
  have hk := factorMean_nonneg q a 1
  have hmg : (mass b*lower b:ℝ) ≤ (m:ℝ)*g := by
    have hh := mul_le_mul_of_nonneg_right hY (Rat.cast_nonneg.mpr hlg.le)
    have hp := mul_le_mul_of_nonneg_left hlow hmp.le
    dsimp only [Y] at hh
    nlinarith only [hp,hh]
  have hfirst : (factorMean q a 1)^m ≤ (1/(1+mass b*lower b/32)^32:ℚ) := by
    have he := pow_le_pow_left₀ hk (show factorMean q a 1 ≤ Real.exp (-g) by
      dsimp only [g]; linarith [Real.add_one_le_exp (-(1-factorMean q a 1))]) m
    rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg,←one_div] at he
    apply he.trans
    push_cast; apply one_div_le_one_div_of_le (by positivity)
    let x := (mass b:ℝ)*(lower b:ℝ)
    have hx : 0≤x := mul_nonneg (Rat.cast_nonneg.mpr hT.le) (Rat.cast_nonneg.mpr hlg.le)
    have hh := pow_le_pow_left₀ (by positivity : 0≤1+x/32)
      (show 1+x/32≤Real.exp (x/32) by linarith [Real.add_one_le_exp (x/32)]) 32
    rw [←Real.exp_nat_mul,show (32:ℕ)*(x/32)=x by push_cast; ring] at hh
    exact hh.trans (Real.exp_le_exp.mpr hmg)
  have hf j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hf).le
  have hM : M ≤ (productCap b:ℝ) := by
    have h := unmarked_product_exterior (by omega : 2 ≤ m+1) z i 0 (by simpa using v.total)
    simp only [dist_zero_right] at h
    have hh := Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
    have he := (hh ▸ mul_le_mul_of_nonneg_left h (norm_nonneg (z i)))
    rw [v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hap.le,Real.exp_sub,
      mul_div_assoc',le_div_iff₀ (Real.exp_pos _)] at he
    dsimp only [productCap]; push_cast
    apply le_min
    · rw [le_div_iff₀ (by positivity)]
      have hlo := Real.quadratic_le_exp_of_nonneg hap.le
      have hlo' : 1+(b.al:ℝ)+(b.al:ℝ)^2/2 ≤ Real.exp a := by
        linarith only [hlo,al,pow_le_pow_left₀ a0.le al 2]
      nlinarith only [mul_le_mul_of_nonneg_left hlo' (show 0≤M from Finset.prod_nonneg fun j _ => norm_nonneg _),
      he,mul_le_mul ah (show Real.exp 1 ≤ 11/4 by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le hA.le]
    · rw [le_div_iff₀ (by positivity)]
      have hh := pow_le_pow_left₀ (by positivity : 0≤1+(b.al:ℝ)/64)
        (show 1+(b.al:ℝ)/64 ≤ Real.exp (a/64) by linarith [Real.add_one_le_exp (a/64)]) 64
      rw [←Real.exp_nat_mul,show (64:ℕ)*(a/64)=a by push_cast; ring] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤M from Finset.prod_nonneg fun j _ => norm_nonneg _),
        he,mul_le_mul ah (show Real.exp 1 ≤ 68/25 by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le hA.le]
  have hr : ‖mean q‖ ≤ min 1 ((5/4)*(b.ah:ℝ)*b.sh+2*(b.uh:ℝ)*(b.ah:ℝ)^2*b.sh) := by
    apply le_min (QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1)
    have h := v.reciprocal_mean_mass_error hm0 ζ hζ
    change ‖((a*s:ℝ):ℂ)-mean q‖ ≤ _+2*g at h
    have hh := norm_sub_norm_le (mean q) ((a*s:ℝ):ℂ)
    rw [norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hap.le hs.le)] at hh
    nlinarith only [hh,h,hdev,hupper,hAs,mul_le_mul_of_nonneg_left hAy u0]
  have ht : (Real.sqrt s)^m ≤ (b.sh:ℝ)^149 := by
    calc _ ≤ (Real.sqrt s)^(2*149) := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs1) (by omega)
         _ = s^149 := by rw [pow_mul,Real.sq_sqrt hs.le]
         _ ≤ _ := pow_le_pow_left₀ hs.le sh _
  let J := jointProduct (fun k => z (i.succAbove k)) q
  let E := ‖(a:ℂ)*mean q*J‖
  have hJ := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl M)
  change E ≤ M*‖mean q‖*(Real.sqrt s)^m at hJ
  have hcenter : E ≤ (core b:ℝ) := by
    have m0 : 0≤M := Finset.prod_nonneg fun j _ => norm_nonneg _
    dsimp only [core]; push_cast
    apply le_min
    · have hδ := v.joint_deficit_gt_hundredth hm ζ hζ
      change 1/100 < 1-M*‖mean q‖ at hδ
      have he := mul_le_of_le_one_right (mul_nonneg m0 (norm_nonneg (mean q)))
        (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs1) (n:=m))
      linarith only [hδ,hJ,he]
    apply le_min
    · have hsigned := v.signed_core_radius hm0 ζ hζ
      change E ≤ _ at hsigned
      have hfrac := one_div_le_one_div_of_le (by positivity : 0<300*(b.al:ℝ))
        (mul_le_mul (by linarith : (300:ℝ) ≤ (m:ℝ)+1) al a0.le (by positivity))
      linarith only [hsigned,hfrac,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<299) hmR,ah]
    · apply hJ.trans
      exact mul_le_mul (mul_le_mul hM hr (norm_nonneg _) (m0.trans hM)) ht
        (pow_nonneg (Real.sqrt_nonneg _) _) (mul_nonneg (m0.trans hM) ((norm_nonneg _).trans hr))
  exact ⟨hphysical,hlow,hY,hfirst,hcenter⟩

theorem box_excludes {m : ℕ} (hm : 299≤m) {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hdev : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4)
    (b : Box) (hb : accepts b = true)
    (hfit : let q := reciprocalFamily a ζ; let s := secondMoment q
      fits b a s ((1-factorMean q a 1)/(a^2*s))) : False := by
  simp only [accepts,decide_eq_true_eq] at hb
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
  have hrmd : a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤
      (integralPrice (mass b) (lower b) (drift b)/b.sl:ℚ) := by
    let p := drift b
    let L := lower b
    let f := fun t : ℝ => Y*t*Real.exp (-(Y*(99/100)*t*max (L:ℝ) ((p:ℝ)-t/2)))
    have point t (ht : t∈Set.Icc (0:ℝ) 1) : ((b.sl:ℝ)*a^2)*(t*directMajorant q a t) ≤ f t := by
      have hh := v.small_deviation_profile hm ζ hζ hdev ah hlow hupper (Rat.cast_nonneg.mpr hlg.le) u0 ht
      have hs' := mul_le_mul_of_nonneg_right sl (mul_nonneg hmp.le (sq_nonneg a))
      have ht0 := ht.1
      change directMajorant q a t ≤ (m:ℝ)*Real.exp _ at hh
      let e := Real.exp (-((m:ℝ)*a^2*s*(99/100)*t*max (L:ℝ) (3/4-2*(b.ah:ℝ)*(b.uh:ℝ)-t/2)))
      change directMajorant q a t ≤ (m:ℝ)*e at hh
      have fe : f t = ((m:ℝ)*a^2*s)*t*e := by
        dsimp only [f,Y,y,p,drift,L,e]; push_cast; ring_nf
      rw [fe]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(b.sl:ℝ)*a^2*t by positivity),
        mul_le_mul_of_nonneg_right hs' (mul_nonneg ht0 (show 0≤e by dsimp [e]; positivity))]
    have hh := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
      (by exact (by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => ((b.sl:ℝ)*a^2)*(t*directMajorant q a t))).intervalIntegrable _ _)
      (by exact (by dsimp [f]; fun_prop : Continuous f).intervalIntegrable _ _) point
    rw [intervalIntegral.integral_const_mul] at hh
    have he := integral_bound (mass b) (lower b) (drift b) hT hlg Y hY
    change (∫ t in (0:ℝ)..1,f t) ≤ _ at he
    push_cast
    apply (le_div_iff₀ s0).mpr
    nlinarith only [hh,he]
  have hh := direct_integral_test hm0 q a J (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    (le_refl (factorMean q a 1)) (le_refl E)
  push_cast at hh
  have hmul := mul_le_of_le_one_left (show 0≤E from norm_nonneg _)
    (show (m:ℝ)/((m:ℝ)+1)≤1 from (div_le_one (by positivity)).mpr (by linarith))
  have hok : ((1/(1+mass b*lower b/32)^32:ℚ):ℝ)+(core b:ℝ)+
    ((integralPrice (mass b) (lower b) (drift b)/b.sl:ℚ):ℝ)<1 := by exact_mod_cast ok
  linarith only [hok,hh,hfirst,hcenter,hrmd,hmul]

end Borcea.EndpointProfile
