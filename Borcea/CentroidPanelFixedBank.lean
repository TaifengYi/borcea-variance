import Borcea.CentroidPanelFixedScore
import Borcea.RangeBridgeBank

namespace Borcea.FiniteExclusions.Panel.Fixed

open BorceaVariance FiniteCells SharpLog SignedCover CentroidCover CriticalCover
open LowDegreeCover LowDegreeCover.FastCover

/-- Optional certificate data for a four-profile quadrature box. The exact
curvature is reused at every mesh endpoint. Each two-bit digit selects one
of the four upper bounds available on that quadrature panel. -/
inductive Witness where
  | plain
  | quadrature (curvatureNumerator : ℤ) (masks : Array ℕ)
  | join (left right : Witness)

def panelTest (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (masks : Array ℕ) : Bool :=
  let H : ℚ := v/4096
  let n := code-2147483648
  let K : ℚ := ((n%65536:ℕ):ℚ)/65536
  let B : ℚ := ((n/65536%512:ℕ):ℚ)/4
  let N := 4*2^(n/33554432)
  decide (2147483648≤code ∧ H=curvature F t b ∧ 0≤b.sh ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧
    (CombinedFactor R t b B K ∨ 1-H≤K^2)) &&
    decide (∀j : Fin (t.hi+1-t.lo), score (t.lo+j.val) N (masks[j.val]?.getD 0) b
      (min P (2*b.ah)) H K < 1)

theorem panelTest_sound (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (masks : Array ℕ) (pass : panelTest F R P t b code v masks = true) :
    Panel.leaf F R P t b code = true := by
  simp only [panelTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨hc,heq,hs,ha,hr,hs',hK,hfactor⟩,hscore⟩ := pass
  unfold Panel.leaf
  rw [ite_eq_right (Nat.not_lt.mpr hc)]
  dsimp only
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨ha,hr,hs',hK,heq ▸ hfactor⟩,?_⟩
  apply decide_eq_true
  intro j
  rw [← heq]
  exact (score_bound _ _ _ (by positivity) _ _ _ _ hs).trans_lt (hscore j)

def verify (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band) : Bank → Witness → Bool
  | .one e,.plain => RangeBridge.bankLeaf F R P t ⟨e.hint⟩ e.region.val
  | .one e,.quadrature v masks => panelTest (F P t) R P t e.region.val.box e.hint v masks
  | .join _ l r,.join a b => verify F R P t l a && verify F R P t r b
  | _,_ => false

theorem verify_sound (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band)
    (bank : Bank) (w : Witness) (h : verify F R P t bank w = true) :
    bank.test (RangeBridge.bankLeaf F R P t) = true := by
  induction bank generalizing w with
  | one e =>
    cases w with
    | plain => exact h
    | quadrature v masks => exact panelTest_sound _ _ _ _ _ _ _ _ h
    | join _ _ => contradiction
  | join mid l r ihl ihr =>
    cases w with
    | join a b =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ihl _ hl,ihr _ hr⟩
    | plain => contradiction
    | quadrature _ _ => contradiction

/-- The external generation pass may select any masks. This implementation
chooses the smallest fixed-point numerator on each mesh panel. -/
def chooseMask (m N : ℕ) (b : Box) (H K : ℚ) : ℕ := Id.run do
  let mut mask := 0
  for j in [:N] do
    let f := fun k => segmentNum (pick k) m N j b.sh H b.betaAA K b.ah
    let i := if f 0 ≤ f 1 then 0 else 1
    let k := if f 2 ≤ f 3 then 2 else 3
    let digit := if f i ≤ f k then i else k
    mask := mask + (digit <<< (2*j))
  return mask

end Borcea.FiniteExclusions.Panel.Fixed
