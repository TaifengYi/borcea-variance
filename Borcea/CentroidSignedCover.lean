import Borcea.CentroidSignedScore
import Borcea.SeventeenFiniteClosureChecker
import Borcea.SeventeenFiniteClosurePhysical

namespace Borcea.FiniteExclusions.SignedCover
open BorceaVariance CentroidCover FiniteCells

structure Register where
  upper : ℚ → ℚ
  cap : ℚ → ℚ
  offset : ℚ → ℚ

def coarse : Register := ⟨fun u => RootLog.upper (rowFor u),
  fun u => (RootLog.row (rowFor u)).cap,fun _ => 3/4⟩

def logDiffWith (R : Register) (t : Band) (b : Box) : ℚ :=
  (t.hi:ℚ)*R.cap b.ah+R.offset b.ah-t.logLower

abbrev logDiff := logDiffWith coarse

def SignedBound (R : Register) (t : Band) (b : Box) (B K : ℚ) : Prop :=
  b.ah ≤ R.upper b.ah ∧ 0<B ∧ 0<1-logDiffWith R t b/64 ∧
    1≤B*(1-logDiffWith R t b/64)^64 ∧ b.sh≤1 ∧
    1-b.al^2*(2-b.sh)+2*b.ah*((B-B⁻¹)/(t.lo:ℚ)) ≤ K^2

instance (R : Register) (t : Band) (b : Box) (B K : ℚ) : Decidable (SignedBound R t b B K) := by
  unfold SignedBound; infer_instance

def rationalScore (t : Band) (A K : ℚ) : ℚ :=
  K^t.lo+A^2*(1-(1+(t.lo:ℚ)*(1-K))*K^t.lo)/(((t.lo:ℚ)+1)*(1-K)^2)

def primitive (R : Register) (P : ℚ) (t : Band) (b : Box) (K B : ℚ) : Bool :=
  decide (0≤P ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧ K<1 ∧
    (GeometricBound t b K ∨ SignedBound R t b B K) ∧ (3-(t.lo:ℚ)*(1-K))*b.ah^2 ≤ 6*(1-K) ∧
    rationalScore t b.ah K+((t.hi:ℚ)/((t.hi:ℚ)+1))*min P (2*b.ah)*b.rh*b.sh^(t.lo/2)<1)

def leafWith (R : Register) (P : ℚ) (t : Band) (b : Box) : ℕ → Bool
  | 0 => b.rejects t.variance
  | 1 => decide (b.ah≤R.upper b.ah ∧ (t.hi:ℚ)*R.cap b.ah+(t.lo:ℚ)*(b.sh-1)/2+R.offset b.ah<t.logLower)
  | 2 => centerTest t b
  | code+3 => primitive R P t b ((code%65536:ℕ)/65536) ((code/65536:ℕ)/4)

abbrev leaf := leafWith coarse

structure ExtraWith (R : Register) (P : ℚ) (t : Band) (a r s k : ℝ) : Prop where
  base : t.EnvelopeWithProduct P a r s k
  log_est (b : Box) (hb : b.Contains a r s) (hu : b.ah ≤ R.upper b.ah) :
    (t.logLower:ℝ) ≤ (t.hi:ℝ)*(R.cap b.ah)+(t.lo:ℝ)*((b.sh:ℝ)-1)/2+R.offset b.ah
  signed (b : Box) (B : ℚ) (hb : b.Contains a r s) (hu : b.ah≤R.upper b.ah)
    (hB : 0<B) (hp : 0<1-logDiffWith R t b/64) (hcheck : 1≤B*(1-logDiffWith R t b/64)^64) :
    k^2 ≤ 1-a^2*(2-(b.sh:ℝ))+2*(b.ah:ℝ)*(((B:ℝ)-(B:ℝ)⁻¹)/(t.lo:ℝ))
  score {A K : ℝ} (ha : a≤A) (hK : 0≤K) (hK1 : K<1) (hk : k≤K)
    (hmono : (3-(t.lo:ℝ)*(1-K))*A^2≤6*(1-K)) :
    1≤ unitScore t.lo A (1-K)+((t.hi:ℝ)/((t.hi:ℝ)+1))*min (P:ℝ) (2*a)*r*s^(t.lo/2)

abbrev Extra := ExtraWith coarse

theorem leaf_sound {R : Register} {P : ℚ} (t : Band) {a r s k : ℝ} (e : ExtraWith R P t a r s k)
    (b : Box) (hb : b.Contains a r s) (code : ℕ) (valid : leafWith R P t b code=true) : False := by
  match code with
  | 0 => exact CentroidCover.leaf_sound t e.base b hb 0 valid
  | 1 =>
    obtain ⟨hu,hc⟩ := of_decide_eq_true valid
    have h := (Rat.cast_lt (K:=ℝ)).mpr hc
    push_cast at h
    exact h.not_ge (e.log_est b hb hu)
  | 2 => exact CentroidCover.leaf_sound t e.base b hb 2 valid
  | n+3 =>
    let K : ℚ := ((n%65536:ℕ):ℚ)/65536
    let B : ℚ := ((n/65536:ℕ):ℚ)/4
    change primitive R P t b K B=true at valid
    obtain ⟨P0,bal,brl,bsl,K0,K1,geom,mono,test⟩ := of_decide_eq_true valid
    obtain ⟨hal,hah,hrl,hrh,hsl,hsh⟩ := hb
    have hs0 := (sq_nonneg _).trans e.base.feasible.mean_square
    have hr0 := e.base.feasible.mean_nonneg
    have ha0 := e.base.feasible.radius_nonneg
    have hK : 0≤(K:ℝ) := by exact_mod_cast K0
    have hK1 : (K:ℝ)<1 := by exact_mod_cast K1
    have hk : k≤(K:ℝ) := by
      rcases geom with known | ⟨radius,pos,hp,check,sh1,bound⟩
      · exact geometricBound_sound t b e.base ⟨hal,hah,hrl,hrh,hsl,hsh⟩ bal brl bsl K0 known
      · apply (pow_le_pow_iff_left₀ e.base.factor_nonneg hK (by decide : (2:ℕ)≠0)).mp
        have hx := e.signed b B ⟨hal,hah,hrl,hrh,hsl,hsh⟩ radius pos hp check
        have hsh1 : (b.sh:ℝ)≤1 := by exact_mod_cast sh1
        have fac := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (show 0≤(b.al:ℝ) by exact_mod_cast bal) hal 2)
          (show 0≤2-(b.sh:ℝ) by linarith)
        have num := (Rat.cast_le (K:=ℝ)).mpr bound
        push_cast at num
        linarith only [hx,fac,num]
    have phys := e.score hah hK hK1 hk (by exact_mod_cast mono)
    have hp : 0≤(P:ℝ) := by exact_mod_cast P0
    have hm0 := le_min hp (show 0≤2*a by positivity)
    have hm := min_le_min_left (P:ℝ) (show 2*a≤2*(b.ah:ℝ) by linarith)
    have hfrac : 0≤(t.hi:ℝ)/((t.hi:ℝ)+1) := by positivity
    have h1 := mul_le_mul hm hrh hr0 (hm0.trans hm)
    have h2 := mul_le_mul h1 (pow_le_pow_left₀ hs0 hsh (t.lo/2)) (pow_nonneg hs0 _)
      (mul_nonneg (hm0.trans hm) (hr0.trans hrh))
    have mid := mul_le_mul_of_nonneg_left h2 hfrac
    have num := (Rat.cast_lt (K:=ℝ)).mpr test
    simp only [rationalScore,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,
      Rat.cast_one,Rat.cast_natCast,Rat.cast_min,Rat.cast_ofNat] at num
    simp only [unitScore,sub_sub_cancel] at phys
    linarith only [num,phys,mid]

def acceptsWith (R : Register) (P : ℚ) (t : Band) : Tree → Cell → Bool
  | .leaf code,c => leafWith R P t c.box code
  | .split axis l r,c => acceptsWith R P t l (c.halve Interval.left axis) && acceptsWith R P t r (c.halve Interval.right axis)

abbrev accepts := acceptsWith coarse

theorem excludes {R : Register} {P : ℚ} (t : Band) (tree : Tree) {a r s k : ℝ} (e : ExtraWith R P t a r s k)
    (c : Cell) (hv : acceptsWith R P t tree c=true) (hb : c.Contains a r s 0) : False := by
  induction tree generalizing c with
  | leaf code => exact leaf_sound t e c.box (Cell.box_contains hb) code hv
  | split axis l r ihl ihr =>
    obtain ⟨vl,vr⟩ := Bool.and_eq_true_iff.mp hv
    rcases Cell.cover hb axis with hl | hr
    · exact ihl _ vl hl
    · exact ihr _ vr hr

end Borcea.FiniteExclusions.SignedCover
