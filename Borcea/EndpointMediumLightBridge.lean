import Borcea.EndpointHighDriftLightBridge

namespace Borcea.MediumShape
open Borcea.HighDrift (LightBridge.box)
open Borcea.HighDrift.LightBridge (frame price_eq)

def commonPrice (b : Borcea.HighDrift.Light.Box) (h : Coupon) (v : ℕ) : ℚ :=
  let f := Borcea.HighDrift.Light.frame b h.trial
  f.Z*(v:ℚ)/(2*(h.panels:ℚ)^4*100000000)

def counted (b : Borcea.HighDrift.Light.Box) (h : Coupon) (v : ℕ) : Bool :=
  let b' := HighDrift.LightBridge.box b
  let f := b'.frame h.trial
  let t := node h.panels h.top
  decide (0<b'.degree.lo ∧ 0≤b'.radius.lo ∧ 0≤b'.ratio.hi ∧ b'.ratio.hi*b'.second.hi≤1 ∧
    0<h.top ∧ h.top≤h.panels ∧ 0≤h.mean ∧ 2*b'.ratio.hi*b'.second.hi≤h.mean^2) &&
  validBoundary b' h && decide (full f t t+h.mean*boundary b' h+commonPrice b h v<1)

theorem counted_leaf (b : HighDrift.Light.Box) (h : Coupon) (v : ℕ)
    (e : HighDrift.Light.fixed (HighDrift.Light.frame b h.trial) h.panels h.top=v)
    (proof : counted b h v=true) : Receipt (HighDrift.LightBridge.box b) := by
  obtain ⟨hv,hp⟩ := Bool.and_eq_true_iff.mp proof
  obtain ⟨ctl,_⟩ := Bool.and_eq_true_iff.mp hv
  have base := of_decide_eq_true ctl
  have npos : 0<h.panels := base.2.2.2.2.1.trans_le base.2.2.2.2.2.1
  apply Receipt.leaf _ h
  apply Bool.and_eq_true_iff.mpr ⟨hv,?_⟩
  apply decide_eq_true
  have same := price_eq (HighDrift.Light.frame b h.trial) h.panels h.top npos
  change integralPrice ((HighDrift.LightBridge.box b).frame h.trial) h.panels h.top=HighDrift.Light.price _ _ _ at same
  unfold HighDrift.Light.price at same
  rw [e] at same
  change _+_+integralPrice ((HighDrift.LightBridge.box b).frame h.trial) h.panels h.top<1
  rw [same];exact of_decide_eq_true hp

end Borcea.MediumShape
