import Borcea.EndpointHighDriftLight
import Borcea.EndpointHighDriftRows

namespace Borcea.HighDrift.LightBridge
open MediumShape

def frame (b : Light.Frame) : Frame := ⟨b.A,b.Y,b.Z,b.p,b.P,b.j,b.J⟩
def interval (i : Light.Interval) : FiniteCells.Interval := ⟨i.lo,i.hi⟩
def box (b : Light.Box) : MediumShape.Box := ⟨interval b.radius,interval b.second,interval b.ratio,interval b.degree,interval b.angle⟩
def slab (b : Light.Slab) : Slab := ⟨box b.box,b.lo,b.hi⟩
def method : Light.Method→Method
  | .ordinary=>.ordinary | .gaussian=>.gaussian | .marked=>.marked | .radial=>.radial | .split=>.split
def coupon (h : Light.Coupon) : HighDrift.Coupon := ⟨method h.method,h.panels,h.top,h.trial,h.mean,h.w,h.im,h.norm⟩

private theorem ceil_eq (z : ℚ) : z.ceil.toNat=⌈z⌉₊ := by
  rw [Rat.ceil_eq_neg_floor_neg,←Int.ceil_toNat]
  rfl
private theorem sq_eq (k x : ℕ) : Light.sqIter k x=FockArithmetic.sqIter k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Light.sqIter,FockArithmetic.sqIter,ih];rfl
theorem exp_eq (z : ℚ) : Light.expUp z=FockArithmetic.expUp z := by
  unfold Light.expUp FockArithmetic.expUp
  rw [ceil_eq,sq_eq];rfl
theorem full_eq (b : Light.Frame) (l r : ℚ) : Light.full b l r=full (frame b) l r := by unfold Light.full full;rw [exp_eq];rfl
theorem del_eq (b : Light.Frame) (l r : ℚ) : Light.deleted b l r=deleted (frame b) l r := by unfold Light.deleted deleted;rw [exp_eq,full_eq];rfl
theorem node_eq (N k : ℕ) : Light.node N k=node N k := rfl

/-- The common denominator of the first-moment mesh is independent of its
panel index. Summing the fixed-point numerators gives the identical rational price. -/
theorem price_eq (b : Light.Frame) (N k : ℕ) (hp : 0<N) :
    integralPrice (frame b) N k=Light.price b N k := by
  have hn : (N:ℚ)≠0 := by exact_mod_cast hp.ne'
  unfold integralPrice Light.price
  induction k with
  | zero => simp [Light.fixed]
  | succ k ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Light.fixed]
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ k) 4)]
    simp only [del_eq,node_eq,ceil_eq] at *
    change b.Z * _ / _ + b.Z * _ = b.Z * _ / _
    unfold roundUpper node
    push_cast
    field_simp [hn]

theorem ok (b : Light.Slab) (h : Light.Coupon)
    (c : controls (slab b) (coupon h)) (g : guard (slab b) (coupon h))
    (p : Light.priced b h) : Check (slab b) := by
  apply Check.ok _ _ c g
  have hn : 0<h.panels := c.2.2.2.2.1.trans_le c.2.2.2.2.2.1
  change _+_+integralPrice (frame (Light.frame b.box h.trial)) h.panels h.top<1
  rw [price_eq _ _ _ hn]
  have shiftEq : Light.shiftCost b h=shiftCost (slab b) (coupon h) := by
    cases h with | mk k u v t m w i n =>
      cases k <;> simp only [Light.shiftCost,shiftCost,coupon,method,exp_eq] <;> rfl
  change Light.full (Light.frame b.box h.trial) (Light.stop h) (Light.stop h)+Light.shiftCost b h+Light.price (Light.frame b.box h.trial) h.panels h.top<1 at p
  rw [full_eq,shiftEq] at p
  exact p

end Borcea.HighDrift.LightBridge
