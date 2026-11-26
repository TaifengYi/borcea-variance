import Borcea.PanelSum

namespace Borcea.PanelSum

/-- A proposed square root can be verified using its two bounding squares. -/
def checkedRoot (x q : Nat) : Nat :=
  if q*q≤x ∧ x<(q+1)*(q+1) then q else x.sqrt

theorem checkedRoot_eq (x q : Nat) : checkedRoot x q=x.sqrt := by
  unfold checkedRoot
  split
  · rename_i h
    have lower := Nat.sqrt_le x
    have upper := Nat.lt_succ_sqrt x
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro bad
      exact Nat.not_le_of_gt upper (Nat.le_trans (Nat.mul_le_mul bad bad) h.1)
    · apply Nat.le_of_not_gt
      intro bad
      exact Nat.not_le_of_gt h.2 (Nat.le_trans (Nat.mul_le_mul bad bad) lower)
  · rfl

def proposedPower (f : Profile) (x e q : Nat) : Nat :=
  match f with
  | .beta | .retainedBeta =>
    let p := powNum scale x (e/2) (e/2)
    if e%2=0 then p else mulUp scale p (checkedRoot (x*scale) q+1)
  | _ => powNum scale x e e

private theorem proposedPower_eq (f : Profile) (x e q : Nat) : proposedPower f x e q=power f x e := by
  cases f <;> simp only [power,proposedPower,checkedRoot_eq]

def proposedPanel (roots : Nat) (f : Profile) (g : Coefficients) (m j : Nat) : Nat :=
  let w := match f with
    | .beta => g.betaWeight | .linear => g.linearWeight | _ => g.retainedWeight
  let q := roots >>> (96*j)
  let a := proposedPower f (base f m g j j) (m-1) (q%2^48)
  let b := proposedPower f (base f m g j (j+1)) (m-1) ((q >>> 48)%2^48)
  w*((3*j+1)*a+(3*j+2)*b)

private theorem proposedPanel_eq (roots : Nat) (f : Profile) (g : Coefficients) (m j : Nat) :
    proposedPanel roots f g m j=panel f g m j := by
  cases f <;> simp only [proposedPanel,panel,proposedPower_eq]

def proposedTotal (r : Record) (roots : Nat) : Nat :=
  sumNum (fun j => proposedPanel roots (pick ((r.mask >>> (2*j))%4)) r.coefficients r.degreeIndex j) r.panels

def withRoots (r : Record) (roots : Nat) (checked : decide (proposedTotal r roots≤r.bound)=true) : Verified := by
  refine ⟨r,?_⟩
  have eq : proposedTotal r roots=total r.coefficients r.degreeIndex r.panels r.mask := by
    apply congrArg (fun f => sumNum f r.panels)
    funext j
    apply proposedPanel_eq
  apply decide_eq_true
  rw [←eq]
  exact of_decide_eq_true checked

end Borcea.PanelSum
