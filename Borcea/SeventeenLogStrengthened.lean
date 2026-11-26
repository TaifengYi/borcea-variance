import Borcea.CriticalLogCell
import Borcea.CentroidSignedPhysical

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover SignedCover FiniteCells

def realFloor (R : Register) (t : Band) (b : Box) : ℚ :=
  b.al-(b.ah^2+t.variance-1)/12-(11/6)*(max 0 (logDiffWith R t b)/(t.lo:ℚ))

def realFactor (R : Register) (t : Band) (b : Box) : ℚ :=
  1+b.ah^2*b.sh-2*min (b.al*realFloor R t b) (b.ah*realFloor R t b)

structure Strengthened (R : Register) (P : ℚ) (t : Band) (a r s k : ℝ) : Prop where
  signedExtra : ExtraWith R P t a r s k
  local_bounds (b : Box) (hb : b.Contains a r s) (hu : b.ah≤R.upper b.ah) :
    (t.lo:ℝ)*(1-(b.sh:ℝ)) ≤ (1+(b.sh:ℝ))*(logDiffWith R t b:ℝ) ∧
      (realFloor R t b:ℝ) ≤ r ∧ k^2 ≤ (realFactor R t b:ℝ)

def strengthenedReject (R : Register) (t : Band) (b : Box) : Bool :=
  decide (b.ah≤R.upper b.ah ∧ ((1+b.sh)*logDiffWith R t b<(t.lo:ℚ)*(1-b.sh) ∨ b.rh<realFloor R t b))

def CombinedFactor (R : Register) (t : Band) (b : Box) (B K : ℚ) : Prop :=
  GeometricBound t b K ∨ SignedBound R t b B K ∨ (b.ah≤R.upper b.ah ∧ realFactor R t b≤K^2)

instance (R : Register) (t : Band) (b : Box) (B K : ℚ) : Decidable (CombinedFactor R t b B K) := by
  unfold CombinedFactor; infer_instance

theorem strengthenedReject_sound {R : Register} {P : ℚ} {t : Band} {a r s k : ℝ}
    (e : Strengthened R P t a r s k) (b : Box) (hb : b.Contains a r s)
    (h : strengthenedReject R t b=true) : False := by
  obtain ⟨hu,hbad⟩ := of_decide_eq_true h
  obtain ⟨hj,hf,_⟩ := e.local_bounds b hb hu
  rcases hbad with hbad|hbad
  · exact (by exact_mod_cast hbad : (1+(b.sh:ℝ))*(logDiffWith R t b:ℝ)<(t.lo:ℝ)*(1-(b.sh:ℝ))).not_ge hj
  · exact (Rat.cast_lt.mpr hbad : (b.rh:ℝ)<(realFloor R t b:ℝ)).not_ge (hf.trans hb.2.2.2.1)

theorem combinedFactor_sound {R : Register} {P : ℚ} {t : Band} {a r s k : ℝ}
    (e : Strengthened R P t a r s k) (b : Box) (hb : b.Contains a r s)
    {B K : ℚ} (bal : 0≤b.al) (brl : 0≤b.rl) (bsl : 0≤b.sl) (K0 : 0≤K)
    (h : CombinedFactor R t b B K) : k≤(K:ℝ) := by
  rcases h with geom | signed | ⟨hu,hb'⟩
  · exact geometricBound_sound t b e.signedExtra.base hb bal brl bsl K0 geom
  · obtain ⟨radius,pos,hp,check,sh1,bound⟩ := signed
    apply (pow_le_pow_iff_left₀ e.signedExtra.base.factor_nonneg (by exact_mod_cast K0)
      (by decide : (2:ℕ)≠0)).mp
    have hx := e.signedExtra.signed b B hb radius pos hp check
    have hsh1 : (b.sh:ℝ)≤1 := by exact_mod_cast sh1
    have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by exact_mod_cast bal : (0:ℝ)≤b.al) hb.1 2) (by linarith : 0≤2-(b.sh:ℝ))
    have hq := (Rat.cast_le (K:=ℝ)).mpr bound
    push_cast at hq
    linarith only [hx,ht,hq]
  · apply (pow_le_pow_iff_left₀ e.signedExtra.base.factor_nonneg (by exact_mod_cast K0)
      (by decide : (2:ℕ)≠0)).mp
    exact (e.local_bounds b hb hu).2.2.trans (by exact_mod_cast hb')

theorem physical_strengthened {m : ℕ} (R : Register) (t : Band) {P : ℚ}
    (hL : 2≤t.lo) (hLm : t.lo≤m) (hmH : m≤t.hi) (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1))
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ))
    (c : ℂ) (hz : ∑ j,z j=0) (hcost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (U : ℝ) (hU : (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U≤(t.variance:ℝ))
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ))
    (reg : let q := reciprocalFamily a ζ
      ∀ b : Box, b.Contains a ‖mean q‖ (secondMoment q) → b.ah≤R.upper b.ah →
        0≤R.cap b.ah ∧ Real.log ‖(rootPoly z).derivative.eval (z i)‖≤(m:ℝ)*R.cap b.ah+R.offset b.ah) :
    let q := reciprocalFamily a ζ
    Strengthened R P t a ‖mean q‖ (secondMoment q) (factorMean q a 1) := by
  intro q
  refine ⟨physical_signedCoverWith R t hL hLm hmH hlog z i a ha hi c hz hcost hf ζ hζ U hU hUV hP reg,?_⟩
  intro b hb hu
  obtain ⟨hpos,hcap⟩ := reg b hb hu
  have hm' : (m:ℝ)≤t.hi := by exact_mod_cast hmH
  have ht : Real.log ‖(rootPoly z).derivative.eval (z i)‖-Real.log ((m:ℝ)+1) ≤ (logDiffWith R t b:ℝ) := by
    dsimp only [logDiffWith]; push_cast
    linarith only [hcap,hlog,mul_le_mul_of_nonneg_right hm' (show 0≤(R.cap b.ah:ℝ) by exact_mod_cast hpos)]
  obtain ⟨hcent,hfar,hV⟩ := FiniteBeta.critical_data (by omega : 2≤m+1) z i a hi hz
    (fun w h => (hf w h).le) ζ hζ U t.variance hU hUV
  have hc := critical_log_cell (by omega : 0<t.lo) hLm z i ha hb.1 hb.2.1 hi ζ hζ hcent
    hfar hV le_rfl hb.2.2.2.2.2 ht
  have hj := critical_log_jensen_cell (by omega : 0<t.lo) hLm z i hi ζ hζ hfar hb.2.2.2.2.2 ht
  refine ⟨hj,?_,?_⟩
  · simpa only [realFloor,criticalLogFloor,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_max,Rat.cast_zero] using hc.2.1
  · simpa only [realFactor,realFloor,criticalLogFloor,Rat.cast_sub,Rat.cast_div,Rat.cast_add,
      Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_max,
      Rat.cast_zero,Rat.cast_min] using hc.2.2

end Borcea.FiniteExclusions.SharpLog
