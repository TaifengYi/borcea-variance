import Borcea.EndpointHundredthGrid

namespace Borcea.HundredthMass

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checked0 : (List.range 31).all (fun k => good (k+0)) = true := by decide +kernel

private theorem checked1 : (List.range 31).all (fun k => good (k+31)) = true := by decide +kernel

private theorem checked2 : (List.range 31).all (fun k => good (k+62)) = true := by decide +kernel

private theorem checked3 : (List.range 31).all (fun k => good (k+93)) = true := by decide +kernel

private theorem checked4 : (List.range 31).all (fun k => good (k+124)) = true := by decide +kernel

private theorem checked5 : (List.range 31).all (fun k => good (k+155)) = true := by decide +kernel

private theorem checked6 : (List.range 31).all (fun k => good (k+186)) = true := by decide +kernel

private theorem checked7 : (List.range 31).all (fun k => good (k+217)) = true := by decide +kernel

theorem good_of_index {b : ℕ} (h : b<248) : good b = true := by
  by_cases h0 : b<31
  · have hh := List.all_eq_true.mp checked0 (b-0) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 0≤b)] using hh
  by_cases h1 : b<62
  · have hh := List.all_eq_true.mp checked1 (b-31) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 31≤b)] using hh
  by_cases h2 : b<93
  · have hh := List.all_eq_true.mp checked2 (b-62) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 62≤b)] using hh
  by_cases h3 : b<124
  · have hh := List.all_eq_true.mp checked3 (b-93) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 93≤b)] using hh
  by_cases h4 : b<155
  · have hh := List.all_eq_true.mp checked4 (b-124) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 124≤b)] using hh
  by_cases h5 : b<186
  · have hh := List.all_eq_true.mp checked5 (b-155) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 155≤b)] using hh
  by_cases h6 : b<217
  · have hh := List.all_eq_true.mp checked6 (b-186) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 186≤b)] using hh
  have hh := List.all_eq_true.mp checked7 (b-217) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 217≤b)] using hh

end Borcea.HundredthMass
