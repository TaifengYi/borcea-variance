import Borcea.SmallBank23.Physical

namespace Borcea.LowDegreeCover.SmallBank23

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part117_ok : part117.test checkLeaf=true := by decide +kernel
theorem part118_ok : part118.test checkLeaf=true := by decide +kernel
theorem part119_ok : part119.test checkLeaf=true := by decide +kernel
theorem part120_ok : part120.test checkLeaf=true := by decide +kernel
theorem part121_ok : part121.test checkLeaf=true := by decide +kernel
theorem part122_ok : part122.test checkLeaf=true := by decide +kernel
theorem part123_ok : part123.test checkLeaf=true := by decide +kernel
theorem part124_ok : part124.test checkLeaf=true := by decide +kernel
theorem part125_ok : part125.test checkLeaf=true := by decide +kernel
theorem part126_ok : part126.test checkLeaf=true := by decide +kernel
theorem part127_ok : part127.test checkLeaf=true := by decide +kernel
theorem part128_ok : part128.test checkLeaf=true := by decide +kernel
theorem part129_ok : part129.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank23
