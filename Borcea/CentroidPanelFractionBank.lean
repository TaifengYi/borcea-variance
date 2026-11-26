import Borcea.CentroidPanelFractions
import Borcea.CentroidPanelFixedBank

namespace Borcea.FiniteExclusions.Panel.Fixed
open BorceaVariance FiniteCells SharpLog SignedCover CentroidCover CriticalCover
open LowDegreeCover LowDegreeCover.FastCover

def fractionTest (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (masks : Array ℕ) : Bool :=
  let H : ℚ := v/4096
  let n := code-2147483648
  let K : ℚ := ((n%65536:ℕ):ℚ)/65536
  let B : ℚ := ((n/65536%512:ℕ):ℚ)/4
  let N := 4*2^(n/33554432)
  decide (2147483648≤code ∧ H=curvature F t b ∧ 0≤b.sh ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧
    (CombinedFactor R t b B K ∨ 1-H≤K^2)) &&
    decide (∀j : Fin (t.hi+1-t.lo), fastScore (t.lo+j.val) N (masks[j.val]?.getD 0) b
      (min P (2*b.ah)) H K < 1)

theorem fractionTest_sound (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (masks : Array ℕ) (pass : fractionTest F R P t b code v masks = true) :
    panelTest F R P t b code v masks = true := by
  simp only [fractionTest,panelTest,Bool.and_eq_true,decide_eq_true_eq] at pass ⊢
  exact ⟨pass.1,fun j => (score_le_fastScore ..).trans_lt (pass.2 j)⟩

def verifyFractions (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band) : Bank → Witness → Bool
  | .one e,.plain => RangeBridge.bankLeaf F R P t ⟨e.hint⟩ e.region.val
  | .one e,.quadrature v masks => fractionTest (F P t) R P t e.region.val.box e.hint v masks
  | .join _ l r,.join a b => verifyFractions F R P t l a && verifyFractions F R P t r b
  | _,_ => false

theorem verifyFractions_sound (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band)
    (bank : Bank) (w : Witness) (h : verifyFractions F R P t bank w = true) :
    bank.test (RangeBridge.bankLeaf F R P t) = true := by
  apply verify_sound F R P t bank w
  induction bank generalizing w with
  | one e =>
    cases w with
    | plain => exact h
    | quadrature v masks => exact fractionTest_sound _ _ _ _ _ _ _ _ h
    | join _ _ => contradiction
  | join mid l r ihl ihr =>
    cases w with
    | join a b =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ihl _ hl,ihr _ hr⟩
    | plain => contradiction
    | quadrature _ _ => contradiction

end Borcea.FiniteExclusions.Panel.Fixed
