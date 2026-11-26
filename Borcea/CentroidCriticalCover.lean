import Borcea.CentroidWideLogSigned
import Borcea.CentroidBandQuadratic
import Borcea.CentroidFastIntegral

namespace Borcea.FiniteExclusions.CriticalCover
open BorceaVariance SignedCover CentroidCover FiniteCells SharpLog

abbrev Floor := Box → ℚ

def down (x : ℚ) : ℚ := (⌊4096*x⌋:ℚ)/4096

theorem down_le (x : ℚ) : down x≤x := by
  unfold down
  rw [div_le_iff₀ (by norm_num : (0:ℚ)<4096)]
  simpa [mul_comm] using (Int.floor_le (4096*x))

def curvature (F : Floor) (t : Band) (b : Box) : ℚ :=
  down (max (b.betaH t.variance) (2*min (b.al*F b) (b.ah*F b)-b.ah^2*b.sh))

def integral (F : Floor) (t : Band) (b : Box) : ℚ :=
  let u := ⌊4096*b.betaAA⌋
  let h := ⌊4096*max (b.betaH t.variance) (2*min (b.al*F b) (b.ah*F b)-b.ah^2*b.sh)⌋
  fastBetaIntegral u (-h-u) ((t.lo-1)/2)

theorem integral_eq (F : Floor) (t : Band) (b : Box) : integral F t b =
    weightedBetaIntegral (down b.betaAA) (-curvature F t b-down b.betaAA) ((t.lo-1)/2) := by
  simp only [integral,fastBetaIntegral_eq,down,curvature,Int.cast_sub,Int.cast_neg]
  congr 1
  ring

def quadScore (F : Floor) (t : Band) (P : ℚ) (b : Box) (K : ℚ) : ℚ :=
  K^t.lo+Weighted.joint t P b+(t.hi:ℚ)*b.ah^2*upperRoot b.sh*integral F t b

def extraTest (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box)
    (K B : ℚ) (mode : ℕ) : Bool := decide
  (0≤P ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧ K<1 ∧
   (CombinedFactor R t b B K ∨ 1-curvature F t b≤K^2) ∧
   if mode=0 then (3-(t.lo:ℚ)*(1-K))*b.ah^2≤6*(1-K) ∧ rationalScore t b.ah K+Weighted.joint t P b<1
   else if mode=1 then 0<Weighted.gamma t K ∧ Weighted.weightedValue t P b K<1
   else 0≤curvature F t b ∧ 0 ≤ integral F t b ∧ quadScore F t P b K<1)

def leaf (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ) : Bool :=
  if code%2=0 then Weighted.leaf R P t b (code/2)
  else if code=1 then decide (b.rh<F b)
  else let w := (code-3)/2
       extraTest F R P t b ((w%65536:ℕ)/65536) ((w/65536%512:ℕ)/4) (w/33554432)

def accepts (F : Floor) (R : Register) (P : ℚ) (t : Band) : Tree → Cell → Bool
  | .leaf c,b => leaf F R P t b.box c
  | .split axis l r,b => accepts F R P t l (b.halve Interval.left axis) &&
                         accepts F R P t r (b.halve Interval.right axis)

def check (F : Floor) (R : Register) (P : ℚ) (t : Band) (tree : Tree) (b : Cell) : Bool :=
  decide (t.hi≤299) && accepts F R P t tree b

structure Extra (F : Floor) (R : Register) (P : ℚ) (t : Band) (a r s k : ℝ) : Prop where
  weighted : Weighted.Extra R P t a r s k
  floor (b : Box) (hb : b.Contains a r s) : (F b:ℝ)≤r
  endpoint (b : Box) (hb : b.Contains a r s) (dom : 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl) :
    k^2≤1-(curvature F t b:ℝ)
  quad (b : Box) (hb : b.Contains a r s) (dom : 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl)
      (K : ℚ) (hK : 0≤K) (hK1 : K<1) (hk : k≤(K:ℝ))
      (hH : 0≤curvature F t b) (hI : 0 ≤ integral F t b) : 1≤(quadScore F t P b K:ℝ)

theorem leaf_sound {F : Floor} {R : Register} {P : ℚ} {t : Band} {a r s k : ℝ}
    (e : Extra F R P t a r s k) (b : Box) (hb : b.Contains a r s) (code : ℕ)
    (check : leaf F R P t b code=true) : False := by
  unfold leaf at check
  split at check
  · exact Weighted.leaf_sound t e.weighted b hb _ check
  split at check
  · exact (Rat.cast_lt.mpr (of_decide_eq_true check) : (b.rh:ℝ)<(F b:ℝ)).not_ge
      ((e.floor b hb).trans hb.2.2.2.1)
  let w := (code-3)/2
  let K : ℚ := ((w%65536:ℕ):ℚ)/65536
  let B : ℚ := ((w/65536%512:ℕ):ℚ)/4
  change extraTest F R P t b K B (w/33554432)=true at check
  obtain ⟨P0,al,rl,sl,K0,K1,factor,test⟩ := of_decide_eq_true check
  have hk : k≤(K:ℝ) := by
    rcases factor with f | f
    · exact combinedFactor_sound e.weighted.strengthened b hb al rl sl K0 f
    · apply (pow_le_pow_iff_left₀ e.weighted.strengthened.signedExtra.base.factor_nonneg
        (by exact_mod_cast K0) (by decide : (2:ℕ)≠0)).mp
      exact (e.endpoint b hb ⟨al,rl,sl⟩).trans (by exact_mod_cast f)
  split at test
  · exact Weighted.unit_sound e.weighted.strengthened b hb P0 (by exact_mod_cast K0)
      (by exact_mod_cast K1) hk test.1 test.2
  split at test
  · exact (show (Weighted.weightedValue t P b K:ℝ)<1 by exact_mod_cast test.2).not_ge
      (e.weighted.weighted b hb K K0 K1 hk test.1)
  · exact (show (quadScore F t P b K:ℝ)<1 by exact_mod_cast test.2.2).not_ge
      (e.quad b hb ⟨al,rl,sl⟩ K K0 K1 hk test.1 test.2.1)

theorem excludes {F : Floor} {R : Register} {P : ℚ} {t : Band} {a r s k : ℝ}
    (e : Extra F R P t a r s k) (tree : Tree) (c : Cell) (hv : accepts F R P t tree c=true)
    (hb : c.Contains a r s 0) : False := by
  induction tree generalizing c with
  | leaf code => exact leaf_sound e c.box (Cell.box_contains hb) code hv
  | split axis l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hv
    rcases Cell.cover hb axis with hlc|hrc
    · exact ihl _ hl hlc
    · exact ihr _ hr hrc

end Borcea.FiniteExclusions.CriticalCover
