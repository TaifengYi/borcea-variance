import Borcea.EndpointProfileBoxes
import Borcea.EndpointLowSignedProfile

namespace Borcea.EndpointProfile
open BorceaVariance MeasureTheory

structure MassBand where
  lo : ℚ
  hi : ℚ
  det : ℚ
  deriving DecidableEq

def lowBands : List MassBand :=
  [⟨9.4,10.1,1.58⟩,⟨10.1,10.8,2.27⟩,⟨10.8,11.5,3.25⟩,⟨11.5,12,4.22⟩,⟨12,0,1⟩]

private theorem covering_band {Y : ℝ} (h : 47/5 ≤ Y) :
    ∃ k ∈ lowBands, (k.lo:ℝ) ≤ Y ∧ (k.hi = 0 ∨ Y ≤ (k.hi:ℝ)) := by
  by_cases h1 : Y≤10.1
  · exact ⟨⟨9.4,10.1,1.58⟩,by simp [lowBands],by norm_num; linarith,.inr (by norm_num; linarith)⟩
  by_cases h2 : Y≤10.8
  · exact ⟨⟨10.1,10.8,2.27⟩,by simp [lowBands],by norm_num; linarith,.inr (by norm_num; linarith)⟩
  by_cases h3 : Y≤11.5
  · exact ⟨⟨10.8,11.5,3.25⟩,by simp [lowBands],by norm_num; linarith,.inr (by norm_num; linarith)⟩
  by_cases h4 : Y≤12
  · exact ⟨⟨11.5,12,4.22⟩,by simp [lowBands],by norm_num; linarith,.inr (by norm_num; linarith)⟩
  exact ⟨⟨12,0,1⟩,by simp [lowBands],by norm_num; linarith,.inl rfl⟩

def lowMass (b : Box) (k : MassBand) : ℚ := max (mass b) k.lo
def lowDrift (b : Box) (k : MassBand) : ℚ :=
  if k.hi=0 then drift b else max (drift b) (3/4-(k.det-k.det⁻¹)*b.ah/lowMass b k)

def lowAccepts (b : Box) : Bool :=
  decide (0<b.al ∧ 0<b.sl ∧ b.sl≤b.sh ∧ 0≤b.uh ∧ b.al≤b.ah ∧
    (b.sh*(1+b.ah)^2<1 ∨ b.uh < lower b ∨ b.sh<24/25 ∨ lowBands.all (fun k =>
      decide (1/(1+lowMass b k*lower b/32)^32 + core b +
        integralPrice (lowMass b k) (lower b) (lowDrift b k)/b.sl < 1))=true))

private theorem attain_drift {k : MassBand} (hk : k ∈ lowBands) (k0 : k.hi ≠ 0) :
    k.hi≤12 ∧ 0<k.det ∧ 0<1-(k.hi/(49/50)-47/5)/128 ∧
      1≤k.det*(1-(k.hi/(49/50)-47/5)/128)^64 := by
  simp only [lowBands,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> norm_num at *

theorem low_excludes {m : ℕ} (hm : 299≤m) {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (hA : a≤1/5) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hdev : (∑ j,|‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4)
    (b : Box) (hb : lowAccepts b = true)
    (hfit : let q := reciprocalFamily a ζ; let s := secondMoment q
      fits b a s ((1-factorMean q a 1)/(a^2*s))) : False := by
  simp only [lowAccepts,decide_eq_true_eq] at hb
  obtain ⟨bal,bsl,bsh,buh,bah,ok⟩ := hb
  obtain ⟨hphysical,hlow,hY,_,hcenter⟩ := box_estimates hm v ζ hζ hdev b ⟨bal,bsl,bsh,buh,bah⟩ hfit
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let y := a^2*s
  let Y := (m:ℝ)*y
  let D := ∏ j,‖(a:ℂ)-ζ j‖
  let J := jointProduct (fun k => z (i.succAbove k)) q
  let E := ‖(a:ℂ)*mean q*J‖
  obtain ⟨hs96,hY9,hD,hσ,hlog⟩ := v.low_signed_data hm hA ζ hζ hdev
  obtain ⟨al,ah,sl,sh,ul,uh⟩ := hfit
  rcases ok with bad|bad|bad|ok
  · exact hphysical (.inl bad)
  · exact hphysical (.inr bad)
  · have hh : (b.sh:ℝ)<((24/25:ℚ):ℝ) := Rat.cast_lt.mpr bad
    push_cast at hh
    exact (not_lt_of_ge (hs96.trans sh)) hh
  obtain ⟨k,hk,hklo,hkhi⟩ := covering_band hY9
  have hok' := of_decide_eq_true ((List.all_eq_true.mp ok) k hk)
  let T := lowMass b k
  let P := lowDrift b k
  let L := lower b
  let g := 1-factorMean q a 1
  have hm0 : 0<m := by omega
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have s0 : 0<(b.sl:ℝ) := by exact_mod_cast bsl
  have u0 : 0≤(b.uh:ℝ) := by exact_mod_cast buh
  have hap := v.radius_pos
  have hs : 0 < s := s0.trans_le sl
  have hy : 0 < y := mul_pos (sq_pos_of_pos hap) hs
  have hupper := (div_le_iff₀ hy).mp uh
  have hlg : 0<lower b := (one_div_pos.mpr (by linarith : 0<8*b.ah+4)).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hmass : 0<mass b := by dsimp [mass]; positivity
  have hT : 0<T := hmass.trans_le (le_max_left _ _)
  have hT' : 0<(T:ℝ) := Rat.cast_pos.mpr hT
  have hTY : (T:ℝ)≤Y := by rw [show (T:ℝ)=max (mass b:ℝ) (k.lo:ℝ) by dsimp [T,lowMass]; push_cast; rfl]; exact max_le hY hklo
  have hμ : (P:ℝ)*y ≤ a*(mean q).re := by
    have hbase : (drift b:ℝ)*y ≤ a*(mean q).re := by
      have hme := v.reciprocal_mean_mass_error hm0 ζ hζ
      have he := (Complex.re_le_norm (((a*s:ℝ):ℂ)-mean q)).trans hme
      rw [Complex.sub_re,Complex.ofReal_re] at he
      change _ ≤ _+2*g at he
      change _ ≤ a*s/4 at hdev
      have hh := mul_le_mul_of_nonneg_left (show (3/4)*(a*s)-2*g ≤ (mean q).re by linarith only [he,hdev]) hap.le
      have hag := mul_le_mul_of_nonneg_left hupper hap.le
      have hAV := mul_le_mul_of_nonneg_right ah (mul_nonneg u0 hy.le)
      dsimp only [drift]; push_cast
      dsimp only [y,g,q,s] at hh hag hAV ⊢
      nlinarith only [hh,hag,hAV]
    dsimp only [P,lowDrift]
    split_ifs with hzero
    · exact hbase
    · rw [Rat.cast_max,max_mul_of_nonneg _ _ hy.le]; apply max_le hbase
      have hku := hkhi.resolve_left hzero
      obtain ⟨hle,hB,hx,hpow⟩ := attain_drift hk hzero
      have hxr : (0:ℝ)<↑(1-(k.hi/(49/50)-47/5)/128 : ℚ) := Rat.cast_pos.mpr hx
      have hpr : ((1:ℚ):ℝ) ≤ ↑(k.det*(1-(k.hi/(49/50)-47/5)/128)^64 : ℚ) := Rat.cast_le.mpr hpow
      push_cast at hxr hpr
      have hdet := low_signed_drift (D:=D) (H:=(k.hi:ℝ)) (B:=(k.det:ℝ)) hD
        (hlog (hku.trans (by exact_mod_cast hle))) hku (by exact_mod_cast hB)
        hxr hpr
      have hgap : 0 ≤ (k.det:ℝ)-(k.det:ℝ)⁻¹ := by
        have hd : 1≤k.det := by
          simp only [lowBands,List.mem_cons,List.not_mem_nil,or_false] at hk
          rcases hk with rfl|rfl|rfl|rfl|rfl <;> norm_num
        have hd' : (1:ℝ)≤k.det := by exact_mod_cast hd
        exact sub_nonneg.mpr ((inv_le_one_of_one_le₀ hd').trans hd')
      let C := (k.det:ℝ)-(k.det:ℝ)⁻¹
      have haux : (T:ℝ)*(a*(3/4*a*s-(mean q).re)) ≤ C*(b.ah:ℝ)*y := by
        have hsig := mul_le_mul_of_nonneg_left (hσ.trans hdet) hap.le
        have hC := mul_le_mul_of_nonneg_right ah hgap
        by_cases hb : 0 ≤ a*(3/4*a*s-(mean q).re)
        · have hh := mul_le_mul_of_nonneg_right hTY hb
          have hie := mul_le_mul_of_nonneg_right (show (m:ℝ)*(a*(3/4*a*s-(mean q).re)) ≤ C*(b.ah:ℝ) by
            dsimp only [C]; nlinarith only [hsig,hC]) hy.le
          dsimp only [Y] at hh
          nlinarith only [hh,hie]
        · exact (mul_nonpos_of_nonneg_of_nonpos hT'.le (le_of_not_ge hb)).trans
            (mul_nonneg (mul_nonneg hgap (hap.trans_le ah).le) hy.le)
      push_cast
      change (3/4-C*(b.ah:ℝ)/(T:ℝ))*y ≤ a*(mean q).re
      have hh : (3/4)*y-a*(mean q).re ≤ C*(b.ah:ℝ)*y/(T:ℝ) := by
        apply (le_div_iff₀ hT').mpr
        dsimp only [y] at haux ⊢
        nlinarith only [haux]
      rw [sub_mul,show C*(b.ah:ℝ)/(T:ℝ)*y=C*(b.ah:ℝ)*y/(T:ℝ) by ring]
      linarith only [hh]
  have hfirst : (factorMean q a 1)^m ≤ (1/(1+T*L/32)^32:ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right hTY (Rat.cast_nonneg.mpr hlg.le)
    have h2 := mul_le_mul_of_nonneg_left hlow hmp.le
    have hx : (T:ℝ)*(L:ℝ) ≤ (m:ℝ)*(1-factorMean q a 1) := by dsimp only [Y,y,s,q,L] at *; nlinarith only [h1,h2]
    push_cast
    exact endpoint_one_minus_power_le (factorMean_nonneg q a 1)
      (mul_nonneg hT'.le (Rat.cast_nonneg.mpr hlg.le)) hx
  have hrmd : a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤
      (integralPrice (T) (lower b) (P)/b.sl:ℚ) := by
    let f := fun t : ℝ => Y*t*Real.exp (-(Y*(99/100)*t*max (L:ℝ) ((P:ℝ)-t/2)))
    have point t (ht : t∈Set.Icc (0:ℝ) 1) : ((b.sl:ℝ)*a^2)*(t*directMajorant q a t) ≤ f t := by
      have hh := v.profile_of_drift hm ζ hζ hlow hμ (Rat.cast_nonneg.mpr hlg.le) ht
      have hs' := mul_le_mul_of_nonneg_right sl (mul_nonneg hmp.le (sq_nonneg a))
      have ht0 := ht.1
      change directMajorant q a t ≤ (m:ℝ)*Real.exp _ at hh
      let e := Real.exp (-((m:ℝ)*a^2*s*(99/100)*t*max (L:ℝ) ((P:ℝ)-t/2)))
      change directMajorant q a t ≤ (m:ℝ)*e at hh
      have fe : f t = ((m:ℝ)*a^2*s)*t*e := by
        dsimp only [f,Y,y,L,e]; push_cast; ring_nf
      rw [fe]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(b.sl:ℝ)*a^2*t by positivity),
        mul_le_mul_of_nonneg_right hs' (mul_nonneg ht0 (show 0≤e by dsimp [e]; positivity))]
    have hh := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
      (by exact (by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => ((b.sl:ℝ)*a^2)*(t*directMajorant q a t))).intervalIntegrable _ _)
      (by exact (by dsimp [f]; fun_prop : Continuous f).intervalIntegrable _ _) point
    rw [intervalIntegral.integral_const_mul] at hh
    have he := integral_bound (T) (lower b) (P) hT hlg Y hTY
    change (∫ t in (0:ℝ)..1,f t) ≤ _ at he
    push_cast
    apply (le_div_iff₀ s0).mpr
    nlinarith only [hh,he]
  have hh := direct_integral_test hm0 q a J (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    (le_refl (factorMean q a 1)) (le_refl E)
  push_cast at hh
  have hmul := mul_le_of_le_one_left (show 0≤E from norm_nonneg _)
    (show (m:ℝ)/((m:ℝ)+1)≤1 from (div_le_one (by positivity)).mpr (by linarith))
  have hok : ((1/(1+T*lower b/32)^32:ℚ):ℝ)+(core b:ℝ)+
    ((integralPrice (T) (lower b) (P)/b.sl:ℚ):ℝ)<1 := by exact_mod_cast hok'
  linarith only [hok,hh,hfirst,hcenter,hrmd,hmul]

end Borcea.EndpointProfile
