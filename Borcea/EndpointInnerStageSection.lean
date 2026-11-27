import Borcea.EndpointInnerSignedPrefixPrice

namespace Borcea.InnerSignedAnnulus.High
open InnerRatioGrid

def sectionAmount (b : Row) (s L : ℚ) (N off : ℕ) : ℕ→ℕ
  | 0 => 0
  | len+1 => sectionAmount b s L N off len + weighted b s L N (off+len)

theorem prefix_add_section (b : Row) (s L : ℚ) (N off len : ℕ) :
    prefixAmount b s L N (off+len)=prefixAmount b s L N off+sectionAmount b s L N off len := by
  induction len with
  | zero => simp [sectionAmount]
  | succ len ih =>
    rw [Nat.add_succ, show ∀j,prefixAmount b s L N (j+1) =
      prefixAmount b s L N j + weighted b s L N j by intro j; simp [prefixAmount,Finset.sum_range_succ],
      ih,sectionAmount,Nat.add_assoc]

theorem section_step {b : Row} {s L : ℚ} {N off len v w : ℕ}
    (h : prefixAmount b s L N off=v) (k : sectionAmount b s L N off len=w) :
    prefixAmount b s L N (off+len)=v+w := by rw [prefix_add_section,h,k]

def budgetGood (b : Row) (s K : ℚ) (N val : ℕ) : Prop :=
  0<N ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 0<s ∧ s≤1 ∧ (val:ℚ)/1000000<K
instance (b : Row) (s K : ℚ) (N val : ℕ) : Decidable (budgetGood b s K N val) := by
  unfold budgetGood;infer_instance

theorem of_section {b : Row} {s L K : ℚ} {N v : ℕ} (h : prefixAmount b s L N N=v)
    (k : budgetGood b s K N v) : Good b s L K N := by
  change 0<N ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 0<s ∧ s≤1 ∧ (prefixAmount b s L N N:ℚ)/1000000<K
  rw [h];exact k

end Borcea.InnerSignedAnnulus.High
