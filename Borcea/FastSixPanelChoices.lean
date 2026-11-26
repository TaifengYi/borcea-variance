import Borcea.FastSixStages

/-! On each sextic quadrature panel a single majorant suffices. Recording
which polynomial attained the minimum avoids computing three unused exact
integrals when the kernel checks the certificate. -/
namespace Borcea.LowDegreeCover.FastPanelChoices
open FiniteCells FiniteExclusions FastCover FastStages ProjectedQuadrature SexticQuadrature

def sideValue (choice : ℕ) (s H A K ah l u : ℚ) (before : Bool) : ℚ :=
  let cs := curves H A K ah
  match choice with
  | 0 => 5*cb 5 s*cs.beta.integral l u
  | 1 => 5*cl 5 s*cs.linear.integral l u
  | 2 => 5*s*(cs.retainedBeta before).integral l u
  | _ => 5*s*(cs.retainedLinear before).integral l u

theorem side_le (choice : ℕ) (s H A K ah l u : ℚ) (before : Bool) :
    side s H A K ah l u before ≤ sideValue choice s H A K ah l u before := by
  rcases choice with _|k
  · exact (min_le_left _ _).trans (min_le_left _ _)
  rcases k with _|k
  · exact (min_le_left _ _).trans (min_le_right _ _)
  rcases k with _|k
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def best (s H A K ah l u : ℚ) (before : Bool) : ℕ :=
  let value := fun k => sideValue k s H A K ah l u before
  let a := if value 0 ≤ value 1 then 0 else 1
  let b := if value 2 ≤ value 3 then 2 else 3
  if value a ≤ value b then a else b

def mask (N : ℕ) (b : Box) (H K : ℚ) : ℕ :=
  let A := b.al^2*b.sl
  ∑ j ∈ Finset.range N,
    let l := grid N j
    let u := grid N (j+1)
    let pick := best b.sh H A K b.ah
    let bits := if 1≤b.ah*l then 4*pick l u false
      else if b.ah*u≤1 then pick l u true
      else pick l (1/b.ah) true+4*pick (1/b.ah) u false
    bits*16^j

def panelValue (bits : ℕ) (s H A K ah l u : ℚ) : ℚ :=
  let pre := sideValue (bits%4) s H A K ah
  let post := sideValue (bits/4%4) s H A K ah
  if 1≤ah*l then post l u false
  else if ah*u≤1 then pre l u true
  else pre l (1/ah) true+post (1/ah) u false

theorem panel_le (bits : ℕ) (s H A K ah l u : ℚ) :
    panel s H A K ah l u ≤ panelValue bits s H A K ah l u := by
  unfold panel panelValue
  split_ifs
  · exact side_le .. 
  · exact side_le ..
  · exact add_le_add (side_le ..) (side_le ..)

def score (N bits : ℕ) (b : Box) (M H K : ℚ) :=
  K^5+5/6*(M*b.rh*(upperRoot b.sh)^5)+b.ah^2*
    ∑ j ∈ Finset.range N,
      panelValue (bits/16^j) b.sh H (b.al^2*b.sl) K b.ah (grid N j) (grid N (j+1))

theorem score_le (N bits : ℕ) (b : Box) (M H K : ℚ) :
    FastStages.score N b M H K ≤ score N bits b M H K := by
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.sum_le_sum (fun j _ => panel_le ..)

def check (tbl : DegreeTables 6) (T : OrdinaryTable 6) (h : Hint) (b : Cell) (v : Values) (bits : ℕ) : Bool :=
  if h.rule=14 then
    let er := tbl.energy (degreeEnergyId h)
    decide (er.mass ≤ b.m.lo ∧ 0 ≤ b.a.lo ∧ varianceBound 5 b.box er.cap = v.V ∧
      ordinaryLogCap? tbl T h b er.cap = some v.J ∧ phaseFloor b.box v.V (realFloor b.box v.V v.J) = v.H ∧
      kappa v.V v.H b.box.sh = v.K ∧ 0 ≤ b.box.al ∧ 0 ≤ b.box.rl ∧ 0 ≤ b.box.sl ∧ 0 < panelId h ∧
      score (panelId h) bits b.box b.m.hi v.H v.K < 1)
  else FastStages.check tbl T h b v

theorem check_sound (tbl : DegreeTables 6) (T : OrdinaryTable 6) (h : Hint) (b : Cell) (v : Values)
    (bits : ℕ) (ok : check tbl T h b v bits = true) : FastStages.check tbl T h b v = true := by
  by_cases h14 : h.rule=14
  · simp only [check,h14,ite_true,decide_eq_true_eq] at ok
    obtain ⟨he,ha,hv,hj,hh,hk,hlo,hr,hsl,hp,hlt⟩ := ok
    simp only [FastStages.check,h14,show ¬(14:ℕ)=11 by decide,ite_false,
      Bool.and_eq_true,decide_eq_true_eq,true_and]
    exact ⟨⟨he,ha,hv,hj,hh⟩,rfl,hk,hlo,hr,hsl,hp,(score_le ..).trans_lt hlt⟩
  · simpa only [check,h14,ite_false] using ok

def verify (tbl : DegreeTables 6) (T : OrdinaryTable 6) : Bank → Certificates → Tree → Bool
  | .one e,.plain,_ => degreeChecks tbl T ⟨e.hint⟩ e.region.val
  | .one e,.stage v,.leaf bits => check tbl T ⟨e.hint⟩ e.region.val v bits
  | .join _ l r,.join a b,.split _ u v => verify tbl T l a u && verify tbl T r b v
  | _,_,_ => false

theorem verify_sound (tbl : DegreeTables 6) (T : OrdinaryTable 6) (bank : Bank) (c : Certificates)
    (bits : Tree) (h : verify tbl T bank c bits = true) : bank.test (degreeChecks tbl T) = true := by
  apply FastStages.verify_sound tbl T bank c
  induction bank generalizing c bits with
  | one e =>
    cases c with
    | plain => exact h
    | stage v =>
      cases bits with
      | leaf k => exact check_sound tbl T _ _ _ k h
      | split => contradiction
    | join => cases bits <;> contradiction
  | join mid l r ihl ihr =>
    cases c with
    | plain | stage => cases bits <;> contradiction
    | join a b =>
      cases bits with
      | leaf => contradiction
      | split _ x y =>
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ihl a x ha,ihr b y hb⟩

end Borcea.LowDegreeCover.FastPanelChoices
