import Borcea.EndpointHighDriftLightBridge

namespace Borcea.HighDrift.Ninety
open MediumShape

def exponent (b : MediumShape.Box) (x w : ℚ) : ℚ :=
  let e := 3/5*x^2-9/40*w^2
  e+degreeUpper b e

def guard (b : Slab) (h : HighDrift.Coupon) : Prop :=
  let x := shift b.box h
  match h.method with
  | .radial => x≤3/25 ∧ radialFloor b.box h b.hi ∧ exponent b.box x h.w<32
  | .split => x≤3/25 ∧ radialFloor b.box h b.hi ∧ 0<b.hi ∧ 0≤h.im ∧ 0≤h.norm ∧
      (coeff b.box)^2+(h.im+b.hi/b.box.degree.lo)^2≤h.norm^2 ∧
      exponent b.box x h.w<32 ∧ exponent b.box x h.im<32
  | _ => HighDrift.guard b h

def cost (b : Slab) (h : HighDrift.Coupon) : ℚ :=
  let x := shift b.box h
  match h.method with
  | .radial => h.mean*FockArithmetic.expUp (exponent b.box x h.w)/b.lo
  | .split => max (h.norm*FockArithmetic.expUp (exponent b.box x h.w)/b.lo)
                   (FockArithmetic.expUp (exponent b.box x h.im)/b.lo)
  | _ => HighDrift.shiftCost b h

instance (b : Slab) (h : HighDrift.Coupon) : Decidable (guard b h) := by
  unfold guard
  dsimp only
  cases h.method <;> infer_instance

def paid (b : Light.Slab) (h : Light.Coupon) (v : ℕ) : Prop :=
  let f := Light.frame b.box h.trial
  Light.full f (Light.stop h) (Light.stop h) + cost (LightBridge.slab b) (LightBridge.coupon h) +
    f.Z*(v:ℚ)/(2*(h.panels:ℚ)^4*100000000)<1

instance (b : Light.Slab) (h : Light.Coupon) (v : ℕ) : Decidable (paid b h v) := by
  unfold paid
  infer_instance

inductive Receipt : Slab → Prop
  | old {b : Slab} (r : HighDrift.Check b) : Receipt b
  | leaf (b : Slab) (h : HighDrift.Coupon) (c : HighDrift.controls b h) (g : guard b h)
      (p : full (b.box.frame h.trial) (stop h) (stop h) + cost b h +
        integralPrice (b.box.frame h.trial) h.panels h.top < 1) : Receipt b
  | splitBox (b : Slab) (d : Axis) (t : ℚ)
      (l : Receipt ⟨left b.box d t,b.lo,b.hi⟩) (r : Receipt ⟨right b.box d t,b.lo,b.hi⟩) : Receipt b
  | splitD (b : Slab) (t : ℚ) (l : Receipt {b with hi:=t}) (r : Receipt {b with lo:=t}) : Receipt b

theorem counted_leaf (b : Light.Slab) (h : Light.Coupon) (v : ℕ)
    (e : Light.fixed (Light.frame b.box h.trial) h.panels h.top=v)
    (c : controls (LightBridge.slab b) (LightBridge.coupon h)) (g : guard (LightBridge.slab b) (LightBridge.coupon h))
    (p : paid b h v) : Receipt (LightBridge.slab b) := by
  apply Receipt.leaf _ _ c g
  have hn : 0<h.panels := c.2.2.2.2.1.trans_le c.2.2.2.2.2.1
  have same := LightBridge.price_eq (Light.frame b.box h.trial) h.panels h.top hn
  rw [Light.price,e] at same
  unfold paid at p
  dsimp only at p
  rw [LightBridge.full_eq] at p
  change _+_+integralPrice (LightBridge.frame (Light.frame b.box h.trial)) h.panels h.top<1
  rw [same]
  exact p

end Borcea.HighDrift.Ninety
