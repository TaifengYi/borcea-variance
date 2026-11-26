import Borcea.SeventeenLogStrengthened
import Borcea.SeventeenWeightedPrimitive
import Borcea.SeventeenFineAtlas

namespace Borcea.FiniteExclusions.SharpLog.Weighted
open BorceaVariance CentroidCover SignedCover FiniteCells

def joint (t : Band) (P : ℚ) (b : Box) : ℚ :=
  ((t.hi:ℚ)/((t.hi:ℚ)+1))*min P (2*b.ah)*b.rh*b.sh^(t.lo/2)

def gamma (t : Band) (K : ℚ) : ℚ := 1-K-K/((t.lo:ℚ)-1)

def weightedValue (t : Band) (P : ℚ) (b : Box) (K : ℚ) : ℚ :=
  K^t.lo+joint t P b+b.ah^2*b.sh/(gamma t K^2*((t.lo:ℚ)+1))

def primitive (R : Register) (P : ℚ) (t : Band) (b : Box) (K B : ℚ) (mode : ℕ) : Bool :=
  decide (0≤P ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧ K<1 ∧ CombinedFactor R t b B K ∧
    if mode=0 then (3-(t.lo:ℚ)*(1-K))*b.ah^2 ≤ 6*(1-K) ∧ rationalScore t b.ah K+joint t P b < 1
    else 0 < gamma t K ∧ weightedValue t P b K < 1)

def leaf (R : Register) (P : ℚ) (t : Band) (b : Box) : ℕ → Bool
  | 0 => SignedCover.leafWith R P t b 0
  | 1 => SignedCover.leafWith R P t b 1
  | 2 => SignedCover.leafWith R P t b 2
  | 3 => strengthenedReject R t b
  | n+4 => primitive R P t b ((n%65536:ℕ)/65536) ((n/65536%512:ℕ)/4) (n/33554432)

structure Extra (R : Register) (P : ℚ) (t : Band) (a r s k : ℝ) : Prop where
  strengthened : Strengthened R P t a r s k
  weighted (b : Box) (hb : b.Contains a r s) (K : ℚ) (K0 : 0≤K) (K1 : K<1) (hk : k≤(K:ℝ))
    (hg : 0<gamma t K) : 1≤(weightedValue t P b K:ℝ)

theorem unit_sound {R : Register} {P K : ℚ} {t : Band} {a r s k : ℝ}
    (e : Strengthened R P t a r s k) (b : Box) (hb : b.Contains a r s) (P0 : 0≤P)
    (hK : 0≤(K:ℝ)) (hK1 : (K:ℝ)<1) (hk : k≤(K:ℝ))
    (mono : (3-(t.lo:ℚ)*(1-K))*b.ah^2≤6*(1-K))
    (test : rationalScore t b.ah K+joint t P b<1) : False := by
  obtain ⟨hal,hah,hrl,hrh,hsl,hsh⟩ := hb
  have hs0 := (sq_nonneg _).trans e.signedExtra.base.feasible.mean_square
  have hr0 := e.signedExtra.base.feasible.mean_nonneg
  have ha0 := e.signedExtra.base.feasible.radius_nonneg
  have phys := e.signedExtra.score hah hK hK1 hk (by exact_mod_cast mono)
  have hp : 0≤(P:ℝ) := by exact_mod_cast P0
  have hm0 := le_min hp (show 0≤2*a by positivity)
  have hm := min_le_min_left (P:ℝ) (show 2*a≤2*(b.ah:ℝ) by linarith)
  have hfrac : 0≤(t.hi:ℝ)/((t.hi:ℝ)+1) := by positivity
  have h1 := mul_le_mul hm hrh hr0 (hm0.trans hm)
  have h2 := mul_le_mul h1 (pow_le_pow_left₀ hs0 hsh (t.lo/2)) (pow_nonneg hs0 _)
    (mul_nonneg (hm0.trans hm) (hr0.trans hrh))
  have mid := mul_le_mul_of_nonneg_left h2 hfrac
  have num := (Rat.cast_lt (K:=ℝ)).mpr test
  simp only [joint,rationalScore,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,
    Rat.cast_one,Rat.cast_natCast,Rat.cast_min,Rat.cast_ofNat] at num
  simp only [unitScore,sub_sub_cancel] at phys
  linarith only [num,phys,mid]

theorem leaf_sound {R : Register} {P : ℚ} (t : Band) {a r s k : ℝ} (e : Extra R P t a r s k)
    (b : Box) (hb : b.Contains a r s) (code : ℕ) (h : leaf R P t b code=true) : False := by
  match code with
  | 0 => exact SignedCover.leaf_sound t e.strengthened.signedExtra b hb 0 h
  | 1 => exact SignedCover.leaf_sound t e.strengthened.signedExtra b hb 1 h
  | 2 => exact SignedCover.leaf_sound t e.strengthened.signedExtra b hb 2 h
  | 3 => exact strengthenedReject_sound e.strengthened b hb h
  | n+4 =>
    let K : ℚ := ((n%65536:ℕ):ℚ)/65536
    let B : ℚ := ((n/65536%512:ℕ):ℚ)/4
    change primitive R P t b K B (n/33554432)=true at h
    obtain ⟨P0,al,rl,sl,K0,K1,geom,test⟩ := of_decide_eq_true h
    have hk := combinedFactor_sound e.strengthened b hb al rl sl K0 geom
    split at test
    · exact unit_sound e.strengthened b hb P0 (by exact_mod_cast K0) (by exact_mod_cast K1) hk test.1 test.2
    · have hv := e.weighted b hb K K0 K1 hk test.1
      exact ((Rat.cast_lt (K:=ℝ)).mpr test.2).not_ge (by simpa using hv)

def accepts (R : Register) (P : ℚ) (t : Band) : Tree → Cell → Bool
  | .leaf code,c => leaf R P t c.box code
  | .split axis l r,c => accepts R P t l (c.halve Interval.left axis) && accepts R P t r (c.halve Interval.right axis)

theorem excludes {R : Register} {P : ℚ} (t : Band) (tree : Tree) {a r s k : ℝ} (e : Extra R P t a r s k)
    (c : Cell) (hv : accepts R P t tree c=true) (hb : c.Contains a r s 0) : False := by
  induction tree generalizing c with
  | leaf code => exact leaf_sound t e c.box (Cell.box_contains hb) code hv
  | split axis l r ihl ihr =>
    obtain ⟨vl,vr⟩ := Bool.and_eq_true_iff.mp hv
    rcases Cell.cover hb axis with hl | hr
    · exact ihl _ vl hl
    · exact ihr _ vr hr

end Borcea.FiniteExclusions.SharpLog.Weighted
