import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light

deriving instance DecidableEq for Frame

theorem of_cached_fixed {b : Slab} {h : Coupon} {f : Frame} {v : Nat}
    (hf : frame b.box h.trial=f) (q : fixed f h.panels h.top=v)
    (p : pricedAt b h v) : priced b h :=
  of_fixed (hf ▸ q) p

end Borcea.HighDrift.Light
