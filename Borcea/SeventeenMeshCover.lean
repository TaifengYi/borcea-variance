import Borcea.SeventeenMeshFrame
import Borcea.CriticalJensenRadius

namespace Borcea.FiniteExclusions.SharpLog.Mesh
open BorceaVariance CentroidCover SignedCover FiniteCells

def slack (R : Register) (t : Band) (b : Box) : ℚ :=
  max 0 (logDiffWith R t b-(t.lo:ℚ)*(1-b.sh)/2)

def guard (R : Register) (t : Band) (b : Box) (D : ℚ) : Prop :=
  D=0 ∨ b.ah ≤ R.upper b.ah ∧ 0≤1-(slack R t b+1/2)/64 ∧
    1 ≤ D*(1-(slack R t b+1/2)/64)^64

instance (R : Register) (t : Band) (b : Box) (D : ℚ) : Decidable (guard R t b D) := by
  unfold guard; infer_instance

def lowerRe (R : Register) (t : Band) (b : Box) (D : ℚ) : ℚ :=
  if D=0 then 0 else max (realFloor R t b)
    (b.al-(1-b.sl)-(2*(D+1)^2/(3*D+1))*max 0 (logDiffWith R t b/(t.lo:ℚ)-(1-b.sh)/2))

def betaGap (R : Register) (t : Band) (b : Box) (D : ℚ) : ℚ :=
  if D=0 then b.betaH t.variance else max (b.betaH t.variance)
    (2*min (b.al*lowerRe R t b D) (b.ah*lowerRe R t b D)-b.ah^2*b.sh)

def meshTest (R : Register) (P : ℚ) (t : Band) (b : Box) (K B D : ℚ) (mode : ℕ) : Bool :=
  decide (0≤P ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ guard R t b D ∧
    if mode=0 then b.rh<lowerRe R t b D
    else 0≤K ∧ K<1 ∧ (CombinedFactor R t b B K ∨ 1-betaGap R t b D≤K^2) ∧
      if mode=1 then (3-(t.lo:ℚ)*(1-K))*b.ah^2≤6*(1-K) ∧ rationalScore t b.ah K+Weighted.joint t P b<1
      else if mode=2 then 0<Weighted.gamma t K ∧ Weighted.weightedValue t P b K<1
      else 0≤meshIntegral t.lo (b.al^2*b.sl) (betaGap R t b D) K ∧
        score P t b (b.al^2*b.sl) (betaGap R t b D) K<1)

def leaf (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ) : Bool :=
  if code<67108864 then Weighted.leaf R P t b code
  else
    let n := code-67108864
    meshTest R P t b ((n%65536:ℕ)/65536) ((n/65536%256:ℕ)/4)
      ((n/16777216%128:ℕ)/2) (n/2147483648)

structure Extra (R : Register) (P : ℚ) (t : Band) (a r s k : ℝ) : Prop where
  weighted : Weighted.Extra R P t a r s k
  localCell (b : Box) (hb : b.Contains a r s) (al : 0≤b.al) (rl : 0≤b.rl) (sl : 0≤b.sl)
      (D : ℚ) (hd : guard R t b D) :
    (lowerRe R t b D:ℝ) ≤ r ∧ k^2 ≤ 1-(betaGap R t b D:ℝ) ∧
      ∀ K : ℚ, 0≤K → K<1 → k≤(K:ℝ) → 0≤meshIntegral t.lo (b.al^2*b.sl) (betaGap R t b D) K →
        1 ≤ (score P t b (b.al^2*b.sl) (betaGap R t b D) K:ℝ)

theorem leaf_sound {R : Register} {P : ℚ} (t : Band) {a r s k : ℝ} (e : Extra R P t a r s k)
    (b : Box) (hb : b.Contains a r s) (code : ℕ) (h : leaf R P t b code=true) : False := by
  unfold leaf at h
  split at h
  · exact Weighted.leaf_sound t e.weighted b hb code h
  · let n := code-67108864
    let K : ℚ := ((n%65536:ℕ):ℚ)/65536
    let B : ℚ := ((n/65536%256:ℕ):ℚ)/4
    let D : ℚ := ((n/16777216%128:ℕ):ℚ)/2
    change meshTest R P t b K B D (n/2147483648)=true at h
    obtain ⟨P0,al,rl,sl,hd,test⟩ := of_decide_eq_true h
    obtain ⟨rf,kb,mesh⟩ := e.localCell b hb al rl sl D hd
    split at test
    · exact ((Rat.cast_lt (K:=ℝ)).mpr test).not_ge (rf.trans hb.2.2.2.1)
    · obtain ⟨K0,K1,geo,scoreOK⟩ := test
      have hk : k≤(K:ℝ) := by
        rcases geo with ge|gr
        · exact combinedFactor_sound e.weighted.strengthened b hb al rl sl K0 ge
        · apply (pow_le_pow_iff_left₀ e.weighted.strengthened.signedExtra.base.factor_nonneg
              (by exact_mod_cast K0) (by decide : (2:ℕ)≠0)).mp
          exact kb.trans (by exact_mod_cast gr)
      split at scoreOK
      · exact Weighted.unit_sound e.weighted.strengthened b hb P0 (by exact_mod_cast K0)
          (by exact_mod_cast K1) hk scoreOK.1 scoreOK.2
      · split at scoreOK
        · have h := e.weighted.weighted b hb K K0 K1 hk scoreOK.1
          exact ((Rat.cast_lt (K:=ℝ)).mpr scoreOK.2).not_ge (by simpa using h)
        · exact ((Rat.cast_lt (K:=ℝ)).mpr scoreOK.2).not_ge (by simpa using mesh K K0 K1 hk scoreOK.1)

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

end Borcea.FiniteExclusions.SharpLog.Mesh
