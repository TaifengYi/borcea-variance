import Borcea.EndpointInnerSignedHighIntegral
import Borcea.EndpointInnerSignedHighCore
import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointInnerSignedHighLateLog

namespace Borcea
open BorceaVariance MeasureTheory InnerSignedAnnulus.High InnerRatioGrid

theorem EndpointViolation.inner_signed_from2000_of_bands {m : ℕ} (hm : 2000≤m) (hmU : m≤3500)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b0 : InnerSignedAnnulus.High.Covered ⟨⟨(21/200),(11/100)⟩,⟨(1/6),(3/5)⟩,⟨(21763/1000),(847/20)⟩⟩ (987/1000) (15/4) (177/200))
    (b1 : InnerSignedAnnulus.High.Covered ⟨⟨(21/200),(11/100)⟩,⟨(3/5),(9/10)⟩,⟨(21763/1000),(847/20)⟩⟩ (987/1000) (15/4) (861/1000))
    (b2 : InnerSignedAnnulus.High.Covered ⟨⟨(11/100),(3/25)⟩,⟨(1/6),(3/5)⟩,⟨(23837/1000),(252/5)⟩⟩ (197/200) (15/4) (177/200))
    (b3 : InnerSignedAnnulus.High.Covered ⟨⟨(11/100),(3/25)⟩,⟨(3/5),(9/10)⟩,⟨(23837/1000),(252/5)⟩⟩ (197/200) (15/4) (851/1000))
    (b4 : InnerSignedAnnulus.High.Covered ⟨⟨(3/25),(27/200)⟩,⟨(1/6),(3/5)⟩,⟨(7063/250),(15947/250)⟩⟩ (981/1000) (15/4) (177/200))
    (b5 : InnerSignedAnnulus.High.Covered ⟨⟨(3/25),(27/200)⟩,⟨(3/5),(9/10)⟩,⟨(7063/250),(15947/250)⟩⟩ (981/1000) (15/4) (209/250))
    (b6 : InnerSignedAnnulus.High.Covered ⟨⟨(27/200),(3/20)⟩,⟨(1/6),(3/5)⟩,⟨(35611/1000),(315/4)⟩⟩ (977/1000) (15/4) (177/200))
    (b7 : InnerSignedAnnulus.High.Covered ⟨⟨(27/200),(3/20)⟩,⟨(3/5),(9/10)⟩,⟨(35611/1000),(315/4)⟩⟩ (977/1000) (15/4) (821/1000))
    (b8 : InnerSignedAnnulus.High.Covered ⟨⟨(3/20),(17/100)⟩,⟨(1/6),(3/5)⟩,⟨(8739/200),(2023/20)⟩⟩ (971/1000) (15/4) (177/200))
    (b9 : InnerSignedAnnulus.High.Covered ⟨⟨(3/20),(17/100)⟩,⟨(3/5),(9/10)⟩,⟨(8739/200),(2023/20)⟩⟩ (971/1000) (15/4) (4/5))
    (b10 : InnerSignedAnnulus.High.Covered ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(3/5)⟩,⟨(6936/125),140⟩⟩ (24/25) (15/4) (177/200))
    (b11 : InnerSignedAnnulus.High.Covered ⟨⟨(17/100),(1/5)⟩,⟨(3/5),(9/10)⟩,⟨(6936/125),140⟩⟩ (24/25) (15/4) (771/1000))
    (b12 : InnerSignedAnnulus.High.Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(3/5)⟩,⟨(1884/25),(1008/5)⟩⟩ (471/500) (15/4) (177/200))
    (b13 : InnerSignedAnnulus.High.Covered ⟨⟨(1/5),(6/25)⟩,⟨(3/5),(9/10)⟩,⟨(1884/25),(1008/5)⟩⟩ (471/500) (15/4) (731/1000))
    (b14 : InnerSignedAnnulus.High.Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(3/5)⟩,⟨(85017/1000),(274401/1000)⟩⟩ (369/500) (15/4) (177/200))
    (b15 : InnerSignedAnnulus.High.Covered ⟨⟨(6/25),(7/25)⟩,⟨(3/5),(9/10)⟩,⟨(85017/1000),(274401/1000)⟩⟩ (369/500) (15/4) (691/1000))
    (b16 : InnerSignedAnnulus.High.Covered ⟨⟨(7/25),(33/100)⟩,⟨(1/6),(3/5)⟩,⟨(57859/500),(381151/1000)⟩⟩ (369/500) (15/4) (177/200))
    (b17 : InnerSignedAnnulus.High.Covered ⟨⟨(7/25),(33/100)⟩,⟨(3/5),(9/10)⟩,⟨(57859/500),(381151/1000)⟩⟩ (369/500) (15/4) (16/25))
    (b18 : InnerSignedAnnulus.High.Covered ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(3/5)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (11/2) (177/200))
    (b19 : InnerSignedAnnulus.High.Covered ⟨⟨(33/100),(19/50)⟩,⟨(3/5),(9/10)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (15/4) (591/1000))
    (ha : 21/200≤a) (hA : a≤19/50)
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  let ρ := μ/(a*s)
  let Y := a^2*((m:ℝ)*s)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hM : (2000:ℝ)≤m := by exact_mod_cast hm
  have hMU : (m:ℝ)≤3500 := by exact_mod_cast hmU
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hfloor := v.floor;rw [←hζ,v.mark_eq] at hfloor
  have hs : 0<s := lt_of_lt_of_le (by positivity : 0<1/(1+a)^2) (by
    simpa [q,s,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using hfloor)
  have hρ : μ=ρ*a*s := by dsimp [ρ];field_simp
  have hρlo : 1/6≤ρ := (le_div_iff₀ (mul_pos hp hs)).mpr (by change a*s/6≤μ at hdr;linarith only [hdr])
  have hc := v.subunit_drift_lt_from300 (by omega) (by linarith only [ha]) (by linarith only [hA]) ζ hζ
  change μ<subunitDriftBound a*a*s at hc
  have hρc : ρ≤subunitDriftBound a := (div_le_iff₀ (mul_pos hp hs)).mpr (by nlinarith only [hc])
  have hρhi : ρ≤9/10 := hρc.trans (by unfold subunitDriftBound;split_ifs <;>norm_num)
  have hsL (u : ℝ) (hh : ρ≤u) : μ≤u*a*s := by
    nlinarith only [hρ,mul_le_mul_of_nonneg_right hh (mul_nonneg hp.le hs.le)]
  have hsf : (369/500:ℝ)≤s := by
    by_cases hQ : a≤1/4
    · have H := v.ratio_second_moment_floor hm0 ζ hζ hQ (u:=9/10) (t:=86/100)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsL _ hρhi)
      change (86/100:ℝ)^2≤s at H
      linarith only [H]
    · have h87 : ρ≤7/8 := hρc.trans (by unfold subunitDriftBound;rw [if_neg hQ];split_ifs <;>norm_num)
      have H := v.ratio_second_moment_floor hm0 ζ hζ hA (u:=7/8) (t:=86/100)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsL _ h87)
      change (86/100:ℝ)^2≤s at H
      linarith only [H]
  have small (A : ℝ) (hB : a≤A) (h24 : A≤6/25) : 1-A^2≤s := by
    have H := v.inner_reciprocal_moment (by omega) (hB.trans h24) ζ hζ
    have hlog := (Real.le_log_iff_exp_le (by positivity : 0<(m:ℝ)+1)).mpr
      (Real.exp_one_lt_three.le.trans (by linarith only [hM]))
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
    change _≤(m:ℝ)*(s-1+Real.log (1+a^2)) at H
    apply (mul_le_mul_iff_right₀ hmp).mp
    nlinarith only [hlog,H,mul_le_mul_of_nonneg_left hle hmp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hB 2) hmp.le]
  have row {L : ℚ} (b : Row) (S K : ℚ) (hlo : 0≤(b.radius.lo:ℝ)) (hA1 : (b.radius.hi:ℝ)<1)
      (hb : b.radius.Contains a) (hr : b.ratio.Contains ρ) (hS : (S:ℝ)≤s)
      (hy₀ : (b.mass.lo:ℝ) ≤ 2000*(b.radius.lo:ℝ)^2*(S:ℝ))
      (hy₁ : 3500*(b.radius.hi:ℝ)^2≤b.mass.hi)
      (hbudget : (ρ≤3/5 ∧ (K:ℝ)≤977/1000-9/100) ∨ (K:ℝ)≤977/1000-((b.radius.hi:ℝ)+1/210+1/2000))
      (cert : InnerSignedAnnulus.High.Covered b S L K)
      (hlevel : L=15/4 ∨ (L=11/2 ∧ 33/100≤a ∧ ρ≤3/5)) : False := by
    have bt := hb.2
    have hYlow : (b.mass.lo:ℝ)≤Y := by
      dsimp [Y]
      nlinarith only [hy₀,
        mul_le_mul_of_nonneg_right (mul_le_mul hM (pow_le_pow_left₀ hlo hb.1 2) (sq_nonneg _) hmp.le) hs.le,
        mul_le_mul_of_nonneg_left hS (mul_nonneg (by norm_num : (0:ℝ)≤2000) (sq_nonneg (b.radius.lo:ℝ)))]
    have hYup : Y≤(b.mass.hi:ℝ) := by
      dsimp [Y]
      nlinarith only [hy₁,mul_le_mul_of_nonneg_right (mul_le_mul hMU (pow_le_pow_left₀ hp.le bt 2) (sq_nonneg _) (by norm_num : (0:ℝ)≤3500)) hs.le,
        mul_le_mul_of_nonneg_left hs1 (mul_nonneg (by norm_num : (0:ℝ)≤3500) (sq_nonneg (b.radius.hi:ℝ)))]
    obtain ⟨d,N,he,hy,hr',hg⟩ := cert Y ρ ⟨hYlow,hYup⟩ hr
    let C := ‖(a:ℂ)*mean q*jointProduct (fun j=>z (i.succAbove j)) q‖
    have fl := sharp_origin_floor hm v ζ hζ (le_refl C) (bt.trans_lt hA1)
    have hlog : Real.log ‖originProduct q a 1‖≤-(L:ℝ) := by
      rcases hlevel with hl | ⟨hl,hlo',hs'⟩
      · rw [hl];push_cast;exact fl.1
      · rw [hl];push_cast
        apply v.inner_high_late_log hm ζ hζ hlo' (by linarith only [hA])
        change μ≤3/5*a
        nlinarith only [hsL _ hs',mul_le_mul_of_nonneg_left hs1 (show 0≤3/5*a by positivity)]
    have hi := integral_sound hm0 v ζ hζ d (he ▸ hb) (he ▸ hA1) hr' hy hg hS rfl hρ hlog
    rcases hbudget with ⟨hsmall,cost⟩ | cost
    · have hμ : μ≤3/5*a := by nlinarith only [hsL _ hsmall,mul_le_mul_of_nonneg_left hs1 (show 0≤3/5*a by positivity)]
      have h := v.inner_signed_core_ninety hm ζ hζ (by linarith only [ha]) (by linarith only [hA]) hμ
      change C≤9/100 at h
      linarith only [hi,fl.2,h,cost]
    · have h := v.signed_core_radius hm0 ζ hζ
      change C≤a+1/(((m:ℝ)+1)*a)+1/(m:ℝ) at h
      have hn := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<210)
        (show 210≤((m:ℝ)+1)*a by nlinarith only [mul_le_mul (show (2000:ℝ)≤(m:ℝ)+1 by linarith only [hM]) ha (by norm_num) (by positivity : (0:ℝ)≤(m:ℝ)+1)])
      linarith only [hi,fl.2,h,bt,hn,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2000) hM,cost]
  by_cases hA0 : a≤(11/100)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(21/200),(11/100)⟩,⟨(1/6),(3/5)⟩,⟨(21763/1000),(847/20)⟩⟩ (987/1000) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [ha,hA0]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b0 (Or.inl rfl)
      · push_cast;exact (show ((987/1000):ℝ)≤1-(11/100)^2 by norm_num).trans (small _ hA0 (by norm_num))
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(21/200),(11/100)⟩,⟨(3/5),(9/10)⟩,⟨(21763/1000),(847/20)⟩⟩ (987/1000) (861/1000) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [ha,hA0]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b1 (Or.inl rfl)
      · push_cast;exact (show ((987/1000):ℝ)≤1-(11/100)^2 by norm_num).trans (small _ hA0 (by norm_num))
      · right;norm_num
  by_cases hA1 : a≤(3/25)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(11/100),(3/25)⟩,⟨(1/6),(3/5)⟩,⟨(23837/1000),(252/5)⟩⟩ (197/200) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA0),hA1]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b2 (Or.inl rfl)
      · push_cast;exact (show ((197/200):ℝ)≤1-(3/25)^2 by norm_num).trans (small _ hA1 (by norm_num))
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(11/100),(3/25)⟩,⟨(3/5),(9/10)⟩,⟨(23837/1000),(252/5)⟩⟩ (197/200) (851/1000) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA0),hA1]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b3 (Or.inl rfl)
      · push_cast;exact (show ((197/200):ℝ)≤1-(3/25)^2 by norm_num).trans (small _ hA1 (by norm_num))
      · right;norm_num
  by_cases hA2 : a≤(27/200)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(3/25),(27/200)⟩,⟨(1/6),(3/5)⟩,⟨(7063/250),(15947/250)⟩⟩ (981/1000) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA1),hA2]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b4 (Or.inl rfl)
      · push_cast;exact (show ((981/1000):ℝ)≤1-(27/200)^2 by norm_num).trans (small _ hA2 (by norm_num))
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(3/25),(27/200)⟩,⟨(3/5),(9/10)⟩,⟨(7063/250),(15947/250)⟩⟩ (981/1000) (209/250) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA1),hA2]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b5 (Or.inl rfl)
      · push_cast;exact (show ((981/1000):ℝ)≤1-(27/200)^2 by norm_num).trans (small _ hA2 (by norm_num))
      · right;norm_num
  by_cases hA3 : a≤(3/20)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(27/200),(3/20)⟩,⟨(1/6),(3/5)⟩,⟨(35611/1000),(315/4)⟩⟩ (977/1000) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA2),hA3]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b6 (Or.inl rfl)
      · push_cast;exact (show ((977/1000):ℝ)≤1-(3/20)^2 by norm_num).trans (small _ hA3 (by norm_num))
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(27/200),(3/20)⟩,⟨(3/5),(9/10)⟩,⟨(35611/1000),(315/4)⟩⟩ (977/1000) (821/1000) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA2),hA3]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b7 (Or.inl rfl)
      · push_cast;exact (show ((977/1000):ℝ)≤1-(3/20)^2 by norm_num).trans (small _ hA3 (by norm_num))
      · right;norm_num
  by_cases hA4 : a≤(17/100)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(3/20),(17/100)⟩,⟨(1/6),(3/5)⟩,⟨(8739/200),(2023/20)⟩⟩ (971/1000) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA3),hA4]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b8 (Or.inl rfl)
      · push_cast;exact (show ((971/1000):ℝ)≤1-(17/100)^2 by norm_num).trans (small _ hA4 (by norm_num))
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(3/20),(17/100)⟩,⟨(3/5),(9/10)⟩,⟨(8739/200),(2023/20)⟩⟩ (971/1000) (4/5) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA3),hA4]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b9 (Or.inl rfl)
      · push_cast;exact (show ((971/1000):ℝ)≤1-(17/100)^2 by norm_num).trans (small _ hA4 (by norm_num))
      · right;norm_num
  by_cases hA5 : a≤(1/5)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(3/5)⟩,⟨(6936/125),140⟩⟩ (24/25) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA4),hA5]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b10 (Or.inl rfl)
      · push_cast;exact (show ((24/25):ℝ)≤1-(1/5)^2 by norm_num).trans (small _ hA5 (by norm_num))
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(17/100),(1/5)⟩,⟨(3/5),(9/10)⟩,⟨(6936/125),140⟩⟩ (24/25) (771/1000) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA4),hA5]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b11 (Or.inl rfl)
      · push_cast;exact (show ((24/25):ℝ)≤1-(1/5)^2 by norm_num).trans (small _ hA5 (by norm_num))
      · right;norm_num
  by_cases hA6 : a≤(6/25)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(3/5)⟩,⟨(1884/25),(1008/5)⟩⟩ (471/500) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA5),hA6]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b12 (Or.inl rfl)
      · push_cast;exact (show ((471/500):ℝ)≤1-(6/25)^2 by norm_num).trans (small _ hA6 (by norm_num))
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(1/5),(6/25)⟩,⟨(3/5),(9/10)⟩,⟨(1884/25),(1008/5)⟩⟩ (471/500) (731/1000) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA5),hA6]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b13 (Or.inl rfl)
      · push_cast;exact (show ((471/500):ℝ)≤1-(6/25)^2 by norm_num).trans (small _ hA6 (by norm_num))
      · right;norm_num
  by_cases hA7 : a≤(7/25)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(3/5)⟩,⟨(85017/1000),(274401/1000)⟩⟩ (369/500) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA6),hA7]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b14 (Or.inl rfl)
      · push_cast;exact hsf
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(6/25),(7/25)⟩,⟨(3/5),(9/10)⟩,⟨(85017/1000),(274401/1000)⟩⟩ (369/500) (691/1000) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA6),hA7]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b15 (Or.inl rfl)
      · push_cast;exact hsf
      · right;norm_num
  by_cases hA8 : a≤(33/100)
  · by_cases hz : ρ≤3/5
    · apply row ⟨⟨(7/25),(33/100)⟩,⟨(1/6),(3/5)⟩,⟨(57859/500),(381151/1000)⟩⟩ (369/500) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA7),hA8]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b16 (Or.inl rfl)
      · push_cast;exact hsf
      · left;exact ⟨hz,by norm_num⟩
    · apply row ⟨⟨(7/25),(33/100)⟩,⟨(3/5),(9/10)⟩,⟨(57859/500),(381151/1000)⟩⟩ (369/500) (16/25) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA7),hA8]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b17 (Or.inl rfl)
      · push_cast;exact hsf
      · right;norm_num
  have hA9 : a≤(19/50) := hA
  by_cases hz : ρ≤3/5
  · apply row ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(3/5)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (177/200) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA8),hA9]) (by constructor <;> norm_num <;> linarith only [hρlo,hz]) _ (by norm_num) (by norm_num) _ b18 (Or.inr ⟨rfl,le_of_not_ge hA8,hz⟩)
    · push_cast;exact hsf
    · left;exact ⟨hz,by norm_num⟩
  · apply row ⟨⟨(33/100),(19/50)⟩,⟨(3/5),(9/10)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (591/1000) (by norm_num) (by norm_num) (by constructor <;> norm_num <;> linarith only [(le_of_not_ge hA8),hA9]) (by constructor <;> norm_num <;> linarith only [le_of_not_ge hz,hρhi]) _ (by norm_num) (by norm_num) _ b19 (Or.inl rfl)
    · push_cast;exact hsf
    · right;norm_num

end Borcea
