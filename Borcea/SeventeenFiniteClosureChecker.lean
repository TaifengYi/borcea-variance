import Borcea.SeventeenFiniteClosureEnvelope
import Borcea.FiniteCells148
import Borcea.FiniteCenteredTest

namespace Borcea.FiniteExclusions.CentroidCover

open FiniteCells

structure Band where
  lo : ℕ
  hi : ℕ
  variance : ℚ
  logLower : ℚ
  deriving DecidableEq

def Band.EnvelopeWithProduct (t : Band) (P : ℚ) (a r s k : ℝ) :=
  CentroidEnvelopeWithProduct t.lo t.hi t.variance t.logLower P a r s k

abbrev Band.Envelope (t : Band) := t.EnvelopeWithProduct 1

def rowFor (x : ℚ) : Fin 128 :=
  ⟨min ((256*x).ceil.toNat-1) 127,lt_of_le_of_lt (min_le_right _ _) (by decide)⟩

def logTest (t : Band) (b : Box) : Bool :=
  let i := rowFor b.ah
  decide (b.ah ≤ RootLog.upper i ∧
    (t.hi:ℚ)*(RootLog.row i).cap+(t.lo:ℚ)*(b.sh-1)/2+3/4 < t.logLower)

def centerTest (t : Band) (b : Box) : Bool :=
  let w := b.sh-b.rl^2
  let d := upperRoot (t.variance*w)
  let B := upperRoot (b.ah^2*w)
  decide (0 ≤ b.rl ∧ d < 1 ∧ B/(1-d)<1 ∧
    2*t.variance*d^(t.lo-1)+2*b.ah^3/(((t.lo:ℚ)-1)*(1-d)^3*(1-B/(1-d))^2)<1)

def GeometricBound (t : Band) (b : Box) (K : ℚ) : Prop :=
  b.sh^4 ≤ K^11 ∨ (4*b.ah+2)*(1-K) ≤ b.al^2*b.sl ∨ 1-b.betaH t.variance ≤ K^2

instance (t : Band) (b : Box) (K : ℚ) : Decidable (GeometricBound t b K) := by
  unfold GeometricBound
  infer_instance

def tail (t : Band) (K : ℚ) : ℚ :=
  ((t.hi:ℚ)/(t.lo:ℚ))*(1-(1+(t.lo:ℚ)*(1-K))*K^t.lo)/(((t.lo:ℚ)+1)*(1-K)^2)

def primitiveTest (P : ℚ) (t : Band) (b : Box) (K : ℚ) : Bool :=
  decide (0 ≤ P ∧ 0 ≤ b.al ∧ 0 ≤ b.rl ∧ 0 ≤ b.sl ∧ 0 ≤ K ∧ K < 1 ∧ GeometricBound t b K ∧
    0 ≤ tail t K ∧ K^t.lo+((t.hi:ℚ)/((t.hi:ℚ)+1))*
      min P (2*b.ah)*b.rh*b.sh^(t.lo/2)+b.ah^2*tail t K < 1)

def leafTest (P : ℚ) (t : Band) (b : Box) : ℕ → Bool
  | 0 => b.rejects t.variance
  | 1 => logTest t b
  | 2 => centerTest t b
  | code+3 => primitiveTest P t b ((code:ℚ)/65536)

theorem geometricBound_sound {P : ℚ} (t : Band) (b : Box) {a r s k : ℝ} (h : t.EnvelopeWithProduct P a r s k)
    (hb : b.Contains a r s) {K : ℚ} (bal : 0 ≤ b.al) (brl : 0 ≤ b.rl) (bsl : 0 ≤ b.sl)
    (K0 : 0 ≤ K) (geom : GeometricBound t b K) : k ≤ (K:ℝ) := by
  obtain ⟨hal,hah,hrl,hrh,hsl,hsh⟩ := hb
  have ha0 := h.feasible.radius_nonneg
  have hs0 := (sq_nonneg _).trans h.feasible.mean_square
  have hK : 0 ≤ (K:ℝ) := by exact_mod_cast K0
  have hs1 : k ≤ 1 := by
    apply (pow_le_pow_iff_left₀ h.factor_nonneg zero_le_one (by decide : (11:ℕ)≠0)).mp
    simpa using h.factor_power.trans (pow_le_one₀ hs0 h.feasible.second_le_one)
  rcases geom with hp | hg | hq
  · apply (pow_le_pow_iff_left₀ h.factor_nonneg hK (by decide : (11:ℕ)≠0)).mp
    exact h.factor_power.trans ((pow_le_pow_left₀ hs0 hsh 4).trans (by exact_mod_cast hp))
  · have hgeom : (4*(b.ah:ℝ)+2)*(1-(K:ℝ)) ≤ (b.al:ℝ)^2*b.sl := by exact_mod_cast hg
    have ha := pow_le_pow_left₀ (show 0 ≤ (b.al:ℝ) by exact_mod_cast bal) hal 2
    have hlow := mul_le_mul ha hsl (by exact_mod_cast bsl : 0 ≤ (b.sl:ℝ)) (sq_nonneg a)
    have hh := hgeom.trans (hlow.trans h.factor_gap)
    have hu := mul_le_mul_of_nonneg_right (by linarith : 4*a+2 ≤ 4*(b.ah:ℝ)+2) (sub_nonneg.mpr hs1)
    have hmul := hh.trans hu
    have hpp : 0 < 4*(b.ah:ℝ)+2 := by linarith
    have := (mul_le_mul_iff_right₀ hpp).mp hmul
    linarith
  · apply (pow_le_pow_iff_left₀ h.factor_nonneg hK (by decide : (2:ℕ)≠0)).mp
    exact (h.factor_beta b ⟨hal,hah,hrl,hrh,hsl,hsh⟩ ⟨bal,brl,bsl⟩).trans (by exact_mod_cast hq)


private theorem primitive_sound {P : ℚ} (t : Band) (b : Box) {a r s k : ℝ} (h : t.EnvelopeWithProduct P a r s k)
    (hb : b.Contains a r s) (K : ℚ) (hv : primitiveTest P t b K) : False := by
  obtain ⟨P0,bal,brl,bsl,K0,K1,geom,pos,valid⟩ := of_decide_eq_true hv
  obtain ⟨hal,hah,hrl,hrh,hsl,hsh⟩ := hb
  have ha0 := h.feasible.radius_nonneg
  have hr0 := h.feasible.mean_nonneg
  have hs0 := (sq_nonneg _).trans h.feasible.mean_square
  have hK : 0 ≤ (K:ℝ) := by exact_mod_cast K0
  have hK1 : (K:ℝ) < 1 := by exact_mod_cast K1
  have cap := geometricBound_sound t b h ⟨hal,hah,hrl,hrh,hsl,hsh⟩ bal brl bsl K0 geom
  let M := min P (2*b.ah)
  have hM : min (P:ℝ) (2*a) ≤ (M:ℝ) := by
    dsimp [M]
    push_cast
    exact min_le_min_left _ (by linarith)
  have phys := h.primitive K cap hK1 M hM
  have hratio : 0 ≤ (t.hi:ℝ)/((t.hi:ℝ)+1) := by positivity
  have hM0 : 0 ≤ (M:ℝ) := (le_min (by exact_mod_cast P0) (by positivity : 0 ≤ 2*a)).trans hM
  have hpows := pow_le_pow_left₀ hs0 hsh (t.lo/2)
  have hcore := mul_le_mul
    (mul_le_mul_of_nonneg_left hrh (mul_nonneg hratio hM0)) hpows
    (pow_nonneg hs0 _) (mul_nonneg (mul_nonneg hratio hM0) (hr0.trans hrh))
  have ht : 0 ≤ (tail t K:ℝ) := by exact_mod_cast pos
  have ht' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 hah 2) ht
  have htEq : (tail t K:ℝ) = ((t.hi:ℝ)/(t.lo:ℝ))*(1-(1+(t.lo:ℝ)*(1-(K:ℝ)))*(K:ℝ)^t.lo)/
      (((t.lo:ℝ)+1)*(1-(K:ℝ))^2) := by unfold tail; push_cast; rfl
  have bad := (Rat.cast_lt (K:=ℝ)).mpr valid
  change ((K^t.lo+((t.hi:ℚ)/((t.hi:ℚ)+1))*M*b.rh*b.sh^(t.lo/2)+b.ah^2*tail t K : ℚ) : ℝ) < ((1:ℚ):ℝ) at bad
  push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at bad
  rw [show a^2*((t.hi:ℝ)/(t.lo:ℝ))*(1-(1+(t.lo:ℝ)*(1-(K:ℝ)))*(K:ℝ)^t.lo)/
      (((t.lo:ℝ)+1)*(1-(K:ℝ))^2) = a^2*(tail t K:ℝ) by rw [htEq]; ring] at phys
  exact bad.not_ge (phys.trans (add_le_add (add_le_add_right hcore _) ht'))

private theorem center_sound_aux {P : ℚ} (t : Band) (b : Box) {a r s k : ℝ}
    (h : t.EnvelopeWithProduct P a r s k) (hb : b.Contains a r s) (w B d : ℚ)
    (hw : s-r^2 ≤ (w:ℝ)) (hB : 0 ≤ B) (hd : 0 ≤ d) (hd1 : d < 1) (hy : B/(1-d)<1)
    (hVw : t.variance*w ≤ d^2) (hbw : b.ah^2*w ≤ B^2)
    (ht : 2*t.variance*d^(t.lo-1)+2*b.ah^3/(((t.lo:ℚ)-1)*(1-d)^3*(1-B/(1-d))^2)<1) : False :=
  h.centered b.ah w B d hb.2.1 hw (by exact_mod_cast hB) (by exact_mod_cast hd)
    (by exact_mod_cast hd1) (by exact_mod_cast hy) (by exact_mod_cast hVw)
    (by exact_mod_cast hbw) (by exact_mod_cast ht)

set_option maxHeartbeats 1200000 in
theorem leaf_sound {P : ℚ} (t : Band) {a r s k : ℝ} (h : t.EnvelopeWithProduct P a r s k) (b : Box)
    (hb : b.Contains a r s) (code : ℕ) (hv : leafTest P t b code) : False := by
  match code with
  | 0 => exact Bool.noConfusion ((box_sound h.feasible hb).symm.trans hv)
  | 1 =>
    obtain ⟨hai,hbad⟩ := of_decide_eq_true hv
    have ha := hb.2.1.trans (show (b.ah:ℝ) ≤ (RootLog.upper (rowFor b.ah):ℝ) by exact_mod_cast hai)
    have hl := h.log_bound _ ha
    have hs := mul_le_mul_of_nonneg_left (sub_le_sub_right hb.2.2.2.2.2 1) (Nat.cast_nonneg t.lo : (0:ℝ) ≤ t.lo)
    have hbad' := (Rat.cast_lt (K:=ℝ)).mpr hbad
    push_cast at hbad'
    linarith only [hl,hs,hbad']
  | 2 =>
    let w := b.sh-b.rl^2
    let d := upperRoot (t.variance*w)
    let B := upperRoot (b.ah^2*w)
    obtain ⟨hR,hd1,hy,ht⟩ := of_decide_eq_true hv
    have hrl : 0 ≤ (b.rl:ℝ) := by exact_mod_cast hR
    have hw : s-r^2 ≤ (w:ℝ) := by
      dsimp [w]; push_cast
      exact sub_le_sub hb.2.2.2.2.2 (pow_le_pow_left₀ hrl hb.2.2.1 _)
    exact center_sound_aux t b h hb w B d hw (upperRoot_spec _).1 (upperRoot_spec _).1
      hd1 hy (upperRoot_spec _).2 (upperRoot_spec _).2 ht
  | code+3 => exact primitive_sound t b h hb _ hv

def acceptsWithProduct (P : ℚ) (t : Band) : Tree → Cell → Bool
  | .leaf code,c => leafTest P t c.box code
  | .split axis l r,c => acceptsWithProduct P t l (c.halve Interval.left axis) && acceptsWithProduct P t r (c.halve Interval.right axis)

abbrev accepts := acceptsWithProduct 1

theorem excludesWithProduct {P : ℚ} (t : Band) (tree : Tree) {a r s k : ℝ} (h : t.EnvelopeWithProduct P a r s k)
    (c : Cell) (hv : acceptsWithProduct P t tree c) (hb : c.Contains a r s 0) : False := by
  induction tree generalizing c with
  | leaf code => exact leaf_sound t h c.box (Cell.box_contains hb) code hv
  | split axis l r ihL ihR =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hv
    rcases Cell.cover hb axis with h | h
    · exact ihL _ hl h
    · exact ihR _ hr h

theorem excludes (t : Band) (tree : Tree) {a r s k : ℝ} (h : t.Envelope a r s k)
    (c : Cell) (hv : accepts t tree c) (hb : c.Contains a r s 0) : False :=
  excludesWithProduct t tree h c hv hb

/- The annotation on every leaf is only a proposal; acceptance evaluates the rational
inequality again. The three letters inside the tree denote coordinate bisection. -/
open Lean Elab Term in
elab "centroidTree% " chunks:str+ : term => do
  let mut stack : List Expr := []
  for chunk in chunks do
    for token in chunk.getString.splitOn " " do
      let axis := match token with
        | "a" => some ``Axis.a
        | "r" => some ``Axis.r
        | "s" => some ``Axis.s
        | _ => none
      if let some d := axis then
        let high :: low :: rest := stack | throwError "missing bisection child"
        stack := mkApp3 (mkConst ``Tree.split) (mkConst d) low high :: rest
      else
        let code := match token with
          | "F" => some 0 | "J" => some 1 | "C" => some 2 | s => s.toNat?
        let some n := code | throwError "invalid leaf"
        stack := mkApp (mkConst ``Tree.leaf) (mkNatLit n) :: stack
  let [tree] := stack | throwError "incomplete certificate"
  return tree

end Borcea.FiniteExclusions.CentroidCover
