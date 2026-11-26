import Borcea.StagedSmallBank16.Physical
import Borcea.SumStagedSmallBank16.Stream000

namespace Borcea.LowDegreeCover.SumStagedSmallBank16

open Borcea.LowDegreeCover.StagedSmallBank16
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part000_ok : Borcea.LowDegreeCover.StagedSmallBank16.part000.test checkLeaf=true := Stream000.part000_ok

theorem part001_ok : Borcea.LowDegreeCover.StagedSmallBank16.part001.test checkLeaf=true := Stream000.part001_ok

theorem part002_ok : Borcea.LowDegreeCover.StagedSmallBank16.part002.test checkLeaf=true := Stream000.part002_ok

theorem part003_ok : Borcea.LowDegreeCover.StagedSmallBank16.part003.test checkLeaf=true := Stream000.part003_ok

theorem part004_ok : Borcea.LowDegreeCover.StagedSmallBank16.part004.test checkLeaf=true := Stream000.part004_ok

theorem part005_ok : Borcea.LowDegreeCover.StagedSmallBank16.part005.test checkLeaf=true := Stream000.part005_ok

theorem part006_ok : Borcea.LowDegreeCover.StagedSmallBank16.part006.test checkLeaf=true := Stream000.part006_ok

theorem part007_ok : Borcea.LowDegreeCover.StagedSmallBank16.part007.test checkLeaf=true := Stream000.part007_ok

theorem part008_ok : Borcea.LowDegreeCover.StagedSmallBank16.part008.test checkLeaf=true := Stream000.part008_ok

theorem part009_ok : Borcea.LowDegreeCover.StagedSmallBank16.part009.test checkLeaf=true := Stream000.part009_ok

end Borcea.LowDegreeCover.SumStagedSmallBank16
