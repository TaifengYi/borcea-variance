import Borcea.SeventeenFiniteClosureChecker
import Borcea.CentroidUniformPrimitive

namespace Borcea.FiniteExclusions.UniformCover
open FiniteCells CentroidCover

def prodCap (hiProd : Bool) : ℚ := if hiProd then 1 else 1/2

def jointCap (P a r s : ℚ) : ℚ :=
  min (min P (2*a)*r*s^149) (3*a*(a+1/299))

def primitiveTest (hiProd : Bool) (b : Box) (K : ℚ) : Bool :=
  decide (0 ≤ b.al ∧ 0 ≤ b.rl ∧ 0 ≤ b.sl ∧ 0 ≤ K ∧ K < 1 ∧
    (b.sh^4 ≤ K^11 ∨ (4*b.ah+2)*(1-K) ≤ b.al^2*b.sl ∨
       hiProd = true ∧ 1-b.betaH 1 ≤ K^2) ∧
    K^299+jointCap (prodCap hiProd) b.ah b.rh b.sh+b.ah^2/(300*(1-K)^2)<1)

def leafTest (hiProd : Bool) (b : Box) : ℕ → Bool
  | 0 => hiProd && b.rejects 1
  | 2 => hiProd && centerTest ⟨299,299,1,0⟩ b
  | code+3 => primitiveTest hiProd b ((code:ℚ)/65536)
  | 1 => false

def PhysicalPrimitive (P : ℚ) (a r s k : ℝ) : Prop :=
  ∀ (K : ℝ), 0 ≤ K → K < 1 → k ≤ K →
    1 ≤ K^299+min (min (P:ℝ) (2*a)*r*s^149) (3*a*(a+1/299))+a^2/(300*(1-K)^2)

private theorem primitive_sound (p : Bool) {H : ℕ} {V : ℚ} {a r s k : ℝ}
    (h : CentroidEnvelope 299 H V 0 a r s k) (hV : p=true → V=1)
    (direct : PhysicalPrimitive (prodCap p) a r s k)
    (b : Box) (hb : b.Contains a r s) (K : ℚ) (hv : primitiveTest p b K) : False := by
  obtain ⟨bal,brl,bsl,K0,K1,geom,valid⟩ := of_decide_eq_true hv
  obtain ⟨hal,hah,hrl,hrh,hsl,hsh⟩ := hb
  have ha0 := h.feasible.radius_nonneg
  have hr0 := h.feasible.mean_nonneg
  have hs0 := (sq_nonneg _).trans h.feasible.mean_square
  have hK : 0 ≤ (K:ℝ) := by exact_mod_cast K0
  have hK1 : (K:ℝ) < 1 := by exact_mod_cast K1
  have bound : k ≤ (K:ℝ) := by
    apply CentroidCover.geometricBound_sound ⟨299,H,V,0⟩ b h ⟨hal,hah,hrl,hrh,hsl,hsh⟩ bal brl bsl K0
    rcases geom with mass | gap | ⟨mode,beta⟩
    · exact Or.inl mass
    · exact Or.inr (Or.inl gap)
    · exact Or.inr (Or.inr (by simpa [hV mode] using beta))
  let P := prodCap p
  have hp : 0 ≤ (P:ℝ) := by cases p <;> norm_num [P,prodCap]
  have ha' : 0 ≤ (b.ah:ℝ) := ha0.trans hah
  have hj : min (min (P:ℝ) (2*a)*r*s^149) (3*a*(a+1/299)) ≤
      (jointCap P b.ah b.rh b.sh:ℝ) := by
    dsimp [jointCap]; push_cast
    apply min_le_min
    · have hbnd := min_le_min_left (P:ℝ) (show 2*a ≤ 2*(b.ah:ℝ) by linarith)
      have hpro := mul_le_mul hbnd hrh hr0 (le_min hp (by positivity))
      exact mul_le_mul hpro (pow_le_pow_left₀ hs0 hsh 149) (pow_nonneg hs0 _)
        (mul_nonneg (le_min hp (by positivity)) (hr0.trans hrh))
    · exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hd : a^2/(300*(1-(K:ℝ))^2) ≤ (b.ah:ℝ)^2/(300*(1-(K:ℝ))^2) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ ha0 hah 2) (by positivity)
  have phys := direct K hK hK1 bound
  have num := (Rat.cast_lt (K:=ℝ)).mpr valid
  push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_sub,
    Rat.cast_one,Rat.cast_ofNat] at num
  linarith only [phys,hj,hd,num]

def accepts (p : Bool) : Tree → Cell → Bool
  | .leaf code,c => leafTest p c.box code
  | .split axis l r,c => accepts p l (c.halve Interval.left axis) && accepts p r (c.halve Interval.right axis)

theorem excludes (p : Bool) {H : ℕ} {V : ℚ} {a r s k : ℝ}
    (h : CentroidEnvelope 299 H V 0 a r s k) (hV : p=true → V=1)
    (direct : PhysicalPrimitive (prodCap p) a r s k) (tree : Tree)
    (c : Cell) (hv : accepts p tree c = true) (hb : c.Contains a r s 0) : False := by
  induction tree generalizing c with
  | leaf code =>
    have hh := Cell.box_contains hb
    match code with
    | 0 =>
      obtain ⟨mode,test⟩ := Bool.and_eq_true_iff.mp hv
      have eqn := hV mode
      subst V
      exact Bool.noConfusion ((box_sound h.feasible hh).symm.trans test)
    | 1 => contradiction
    | 2 =>
      obtain ⟨mode,test⟩ := Bool.and_eq_true_iff.mp hv
      have eqn := hV mode
      subst V
      exact CentroidCover.leaf_sound ⟨299,H,1,0⟩ h c.box hh 2 test
    | code+3 => exact primitive_sound p h hV direct c.box hh _ hv
  | split axis l r ihl ihr =>
    obtain ⟨vl,vr⟩ := Bool.and_eq_true_iff.mp hv
    rcases Cell.cover hb axis with hl | hr
    · exact ihl _ vl hl
    · exact ihr _ vr hr

end Borcea.FiniteExclusions.UniformCover
