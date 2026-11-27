import Borcea.EndpointHighDriftLight

namespace Borcea.HighDrift.Light

def bucket (b : Frame) (N k : Nat) : Nat :=
  ((k+1)^4-k^4)*(100000000*deleted b (node N k) (node N (k+1))).ceil.toNat

def part (b : Frame) (N lo : Nat) : Nat→Nat
  | 0 => 0
  | k+1 => part b N lo k+bucket b N (lo+k)

theorem fixed_add (b : Frame) (N lo k : Nat) : fixed b N (lo+k)=fixed b N lo+part b N lo k := by
  induction k with
  | zero => simp [part]
  | succ k ih =>
    rw [Nat.add_succ,fixed,part,ih,Nat.add_assoc]
    rfl

theorem step {b : Frame} {N lo k v w : Nat} (h₁ : fixed b N lo=v) (h₂ : part b N lo k=w) :
    fixed b N (lo+k)=v+w := by rw [fixed_add,h₁,h₂]

def pricedAt (b : Slab) (h : Coupon) (v : Nat) : Prop :=
  let f := frame b.box h.trial
  full f (stop h) (stop h)+shiftCost b h+f.Z*(v:Rat)/(2*(h.panels:Rat)^4*100000000)<1
instance (b : Slab) (h : Coupon) (v : Nat) : Decidable (pricedAt b h v) := by unfold pricedAt;infer_instance
theorem of_fixed {b : Slab} {h : Coupon} {v : Nat} (q : fixed (frame b.box h.trial) h.panels h.top=v)
    (p : pricedAt b h v) : priced b h := by
  unfold priced price;dsimp only;rw [q];exact p

end Borcea.HighDrift.Light
