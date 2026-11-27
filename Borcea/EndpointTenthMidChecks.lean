import Borcea.EndpointTenthMidGrid

namespace Borcea.TenthMid

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : (List.range 65).all good = true := by decide +kernel

theorem good_of_index {b : ℕ} (hb : b<65) : good b = true :=
  List.all_eq_true.mp checked b (List.mem_range.mpr hb)

end Borcea.TenthMid
