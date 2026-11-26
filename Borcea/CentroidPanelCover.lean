import Borcea.CentroidSource14
import Borcea.CentroidCriticalCover

namespace Borcea.FiniteExclusions.Panel
open BorceaVariance CentroidCover SignedCover FiniteCells SharpLog CriticalCover

/-- The four-profile quadrature is evaluated at the actual integral exponent
in every degree in the band. -/
def scores (P : ℚ) (F : Floor) (t : Band) (b : Box) (K : ℚ) (N : ℕ) : Bool :=
  decide (∀ j : Fin (t.hi+1-t.lo), Source14.value (t.lo+j.val) N b (min P (2*b.ah))
    (curvature F t b) K < 1)

def leaf (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ) : Bool :=
  if code<2147483648 then CriticalCover.leaf F R P t b code
  else
    let n := code-2147483648
    let K : ℚ := ((n%65536:ℕ):ℚ)/65536
    let B : ℚ := ((n/65536%512:ℕ):ℚ)/4
    let N := 4*2^(n/33554432)
    decide (0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧
      (CombinedFactor R t b B K ∨ 1-curvature F t b≤K^2)) && scores P F t b K N

def accepts (F : Floor) (R : Register) (P : ℚ) (t : Band) : Tree → Cell → Bool
  | .leaf k,c => leaf F R P t c.box k
  | .split axis l r,c => accepts F R P t l (c.halve Interval.left axis) &&
    accepts F R P t r (c.halve Interval.right axis)

def check (F : Floor) (R : Register) (P : ℚ) (t : Band) (tree : Tree) (c : Cell) : Bool :=
  decide (3≤t.lo ∧ t.hi≤299 ∧ P≤1) && accepts F R P t tree c

structure Extra (F : Floor) (R : Register) (P : ℚ) (t : Band) (m : ℕ) (a r s k : ℝ) : Prop where
  base : CriticalCover.Extra F R P t a r s k
  profile (b : Box) (hb : b.Contains a r s) (bal : 0≤b.al) (brl : 0≤b.rl) (bsl : 0≤b.sl)
      (K : ℚ) (hk : k≤(K:ℝ)) (N : ℕ) (hN : 0<N) :
    1≤(Source14.value m N b (min P (2*b.ah)) (curvature F t b) K:ℝ)

theorem leaf_sound {F : Floor} {R : Register} {P : ℚ} {t : Band} {m : ℕ} {a r s k : ℝ}
    (lo : t.lo≤m) (hi : m≤t.hi) (e : Extra F R P t m a r s k) (b : Box) (hb : b.Contains a r s)
    (code : ℕ) (ok : leaf F R P t b code=true) : False := by
  unfold leaf at ok
  split at ok
  · exact CriticalCover.leaf_sound e.base b hb code ok
  let n := code-2147483648
  let K : ℚ := ((n%65536:ℕ):ℚ)/65536
  let B : ℚ := ((n/65536%512:ℕ):ℚ)/4
  let N := 4*2^(n/33554432)
  obtain ⟨guard,good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bal,brl,bsl,K0,ge⟩ := of_decide_eq_true guard
  have hk : k≤(K:ℝ) := by
    rcases ge with h | h
    · exact combinedFactor_sound e.base.weighted.strengthened b hb bal brl bsl K0 h
    · apply (pow_le_pow_iff_left₀ e.base.weighted.strengthened.signedExtra.base.factor_nonneg
        (by exact_mod_cast K0) (by decide : (2:ℕ)≠0)).mp
      exact (e.base.endpoint b hb ⟨bal,brl,bsl⟩).trans (by exact_mod_cast h)
  have accept := of_decide_eq_true good (⟨m-t.lo,by omega⟩ : Fin (t.hi+1-t.lo))
  change Source14.value (t.lo+(m-t.lo)) N b (min P (2*b.ah)) (curvature F t b) K<1 at accept
  rw [Nat.add_sub_of_le lo] at accept
  have contradiction : (Source14.value m N b (min P (2*b.ah)) (curvature F t b) K:ℝ)<1 := by
    exact_mod_cast accept
  exact contradiction.not_ge (e.profile b hb bal brl bsl K hk N (by dsimp [N]; positivity))

theorem excludes {F : Floor} {R : Register} {P : ℚ} {t : Band} {m : ℕ} {a r s k : ℝ}
    (lo : t.lo≤m) (hi : m≤t.hi) (e : Extra F R P t m a r s k) (tree : Tree) (c : Cell)
    (ok : accepts F R P t tree c=true) (hb : c.Contains a r s 0) : False := by
  induction tree generalizing c with
  | leaf k => exact leaf_sound lo hi e _ (Cell.box_contains hb) k ok
  | split axis l r il ir =>
    obtain ⟨ol,orr⟩ := Bool.and_eq_true_iff.mp ok
    rcases Cell.cover hb axis with hl | hr
    · exact il _ ol hl
    · exact ir _ orr hr

end Borcea.FiniteExclusions.Panel
