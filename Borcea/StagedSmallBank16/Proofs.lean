import Borcea.StagedSmallBank16.Physical
import Borcea.StagedSmallBank16.Stream000
import Borcea.StagedSmallBank16.Stream001
import Borcea.StagedSmallBank16.Stream002
import Borcea.StagedSmallBank16.Stream003
import Borcea.StagedSmallBank16.Stream004
import Borcea.StagedSmallBank16.Stream005
import Borcea.StagedSmallBank16.Stream006
import Borcea.StagedSmallBank16.Stream007
import Borcea.StagedSmallBank16.Stream008
import Borcea.StagedSmallBank16.Stream009
import Borcea.StagedSmallBank16.Stream010
import Borcea.StagedSmallBank16.Stream011
import Borcea.StagedSmallBank16.Stream012
import Borcea.StagedSmallBank16.Stream013
import Borcea.StagedSmallBank16.Stream014
import Borcea.StagedSmallBank16.Stream015
import Borcea.StagedSmallBank16.Stream016
import Borcea.StagedSmallBank16.Stream017
import Borcea.StagedSmallBank16.Stream018
import Borcea.StagedSmallBank16.Stream019
import Borcea.StagedSmallBank16.Stream020
import Borcea.StagedSmallBank16.Stream021
import Borcea.StagedSmallBank16.Stream022
import Borcea.StagedSmallBank16.Stream023
import Borcea.StagedSmallBank16.Stream024
import Borcea.StagedSmallBank16.Stream025
import Borcea.StagedSmallBank16.Stream026
import Borcea.StagedSmallBank16.Stream027
import Borcea.StagedSmallBank16.Stream028
import Borcea.StagedSmallBank16.Stream029

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part000_ok : part000.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part000 = Stream000.part000 from rfl)) Stream000.part000_ok

theorem part001_ok : part001.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part001 = Stream000.part001 from rfl)) Stream000.part001_ok

theorem part002_ok : part002.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part002 = Stream000.part002 from rfl)) Stream000.part002_ok

theorem part003_ok : part003.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part003 = Stream000.part003 from rfl)) Stream000.part003_ok

theorem part004_ok : part004.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part004 = Stream000.part004 from rfl)) Stream000.part004_ok

theorem part005_ok : part005.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part005 = Stream000.part005 from rfl)) Stream000.part005_ok

theorem part006_ok : part006.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part006 = Stream000.part006 from rfl)) Stream000.part006_ok

theorem part007_ok : part007.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part007 = Stream000.part007 from rfl)) Stream000.part007_ok

theorem part008_ok : part008.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part008 = Stream000.part008 from rfl)) Stream000.part008_ok

theorem part009_ok : part009.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part009 = Stream000.part009 from rfl)) Stream000.part009_ok

theorem part010_ok : part010.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part010 = Stream001.part010 from rfl)) Stream001.part010_ok

theorem part011_ok : part011.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part011 = Stream001.part011 from rfl)) Stream001.part011_ok

theorem part012_ok : part012.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part012 = Stream001.part012 from rfl)) Stream001.part012_ok

theorem part013_ok : part013.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part013 = Stream001.part013 from rfl)) Stream001.part013_ok

theorem part014_ok : part014.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part014 = Stream001.part014 from rfl)) Stream001.part014_ok

theorem part015_ok : part015.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part015 = Stream001.part015 from rfl)) Stream001.part015_ok

theorem part016_ok : part016.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part016 = Stream001.part016 from rfl)) Stream001.part016_ok

theorem part017_ok : part017.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part017 = Stream001.part017 from rfl)) Stream001.part017_ok

theorem part018_ok : part018.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part018 = Stream001.part018 from rfl)) Stream001.part018_ok

theorem part019_ok : part019.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part019 = Stream001.part019 from rfl)) Stream001.part019_ok

theorem part020_ok : part020.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part020 = Stream002.part020 from rfl)) Stream002.part020_ok

theorem part021_ok : part021.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part021 = Stream002.part021 from rfl)) Stream002.part021_ok

theorem part022_ok : part022.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part022 = Stream002.part022 from rfl)) Stream002.part022_ok

theorem part023_ok : part023.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part023 = Stream002.part023 from rfl)) Stream002.part023_ok

theorem part024_ok : part024.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part024 = Stream002.part024 from rfl)) Stream002.part024_ok

theorem part025_ok : part025.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part025 = Stream002.part025 from rfl)) Stream002.part025_ok

theorem part026_ok : part026.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part026 = Stream002.part026 from rfl)) Stream002.part026_ok

theorem part027_ok : part027.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part027 = Stream002.part027 from rfl)) Stream002.part027_ok

theorem part028_ok : part028.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part028 = Stream002.part028 from rfl)) Stream002.part028_ok

theorem part029_ok : part029.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part029 = Stream002.part029 from rfl)) Stream002.part029_ok

theorem part030_ok : part030.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part030 = Stream003.part030 from rfl)) Stream003.part030_ok

theorem part031_ok : part031.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part031 = Stream003.part031 from rfl)) Stream003.part031_ok

theorem part032_ok : part032.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part032 = Stream003.part032 from rfl)) Stream003.part032_ok

theorem part033_ok : part033.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part033 = Stream003.part033 from rfl)) Stream003.part033_ok

theorem part034_ok : part034.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part034 = Stream003.part034 from rfl)) Stream003.part034_ok

theorem part035_ok : part035.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part035 = Stream003.part035 from rfl)) Stream003.part035_ok

theorem part036_ok : part036.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part036 = Stream003.part036 from rfl)) Stream003.part036_ok

theorem part037_ok : part037.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part037 = Stream003.part037 from rfl)) Stream003.part037_ok

theorem part038_ok : part038.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part038 = Stream003.part038 from rfl)) Stream003.part038_ok

theorem part039_ok : part039.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part039 = Stream003.part039 from rfl)) Stream003.part039_ok

theorem part040_ok : part040.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part040 = Stream004.part040 from rfl)) Stream004.part040_ok

theorem part041_ok : part041.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part041 = Stream004.part041 from rfl)) Stream004.part041_ok

theorem part042_ok : part042.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part042 = Stream004.part042 from rfl)) Stream004.part042_ok

theorem part043_ok : part043.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part043 = Stream004.part043 from rfl)) Stream004.part043_ok

theorem part044_ok : part044.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part044 = Stream004.part044 from rfl)) Stream004.part044_ok

theorem part045_ok : part045.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part045 = Stream004.part045 from rfl)) Stream004.part045_ok

theorem part046_ok : part046.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part046 = Stream004.part046 from rfl)) Stream004.part046_ok

theorem part047_ok : part047.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part047 = Stream004.part047 from rfl)) Stream004.part047_ok

theorem part048_ok : part048.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part048 = Stream004.part048 from rfl)) Stream004.part048_ok

theorem part049_ok : part049.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part049 = Stream004.part049 from rfl)) Stream004.part049_ok

theorem part050_ok : part050.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part050 = Stream005.part050 from rfl)) Stream005.part050_ok

theorem part051_ok : part051.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part051 = Stream005.part051 from rfl)) Stream005.part051_ok

theorem part052_ok : part052.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part052 = Stream005.part052 from rfl)) Stream005.part052_ok

theorem part053_ok : part053.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part053 = Stream005.part053 from rfl)) Stream005.part053_ok

theorem part054_ok : part054.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part054 = Stream005.part054 from rfl)) Stream005.part054_ok

theorem part055_ok : part055.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part055 = Stream005.part055 from rfl)) Stream005.part055_ok

theorem part056_ok : part056.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part056 = Stream005.part056 from rfl)) Stream005.part056_ok

theorem part057_ok : part057.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part057 = Stream005.part057 from rfl)) Stream005.part057_ok

theorem part058_ok : part058.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part058 = Stream005.part058 from rfl)) Stream005.part058_ok

theorem part059_ok : part059.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part059 = Stream005.part059 from rfl)) Stream005.part059_ok

theorem part060_ok : part060.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part060 = Stream006.part060 from rfl)) Stream006.part060_ok

theorem part061_ok : part061.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part061 = Stream006.part061 from rfl)) Stream006.part061_ok

theorem part062_ok : part062.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part062 = Stream006.part062 from rfl)) Stream006.part062_ok

theorem part063_ok : part063.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part063 = Stream006.part063 from rfl)) Stream006.part063_ok

theorem part064_ok : part064.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part064 = Stream006.part064 from rfl)) Stream006.part064_ok

theorem part065_ok : part065.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part065 = Stream006.part065 from rfl)) Stream006.part065_ok

theorem part066_ok : part066.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part066 = Stream006.part066 from rfl)) Stream006.part066_ok

theorem part067_ok : part067.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part067 = Stream006.part067 from rfl)) Stream006.part067_ok

theorem part068_ok : part068.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part068 = Stream006.part068 from rfl)) Stream006.part068_ok

theorem part069_ok : part069.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part069 = Stream006.part069 from rfl)) Stream006.part069_ok

theorem part070_ok : part070.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part070 = Stream007.part070 from rfl)) Stream007.part070_ok

theorem part071_ok : part071.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part071 = Stream007.part071 from rfl)) Stream007.part071_ok

theorem part072_ok : part072.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part072 = Stream007.part072 from rfl)) Stream007.part072_ok

theorem part073_ok : part073.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part073 = Stream007.part073 from rfl)) Stream007.part073_ok

theorem part074_ok : part074.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part074 = Stream007.part074 from rfl)) Stream007.part074_ok

theorem part075_ok : part075.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part075 = Stream007.part075 from rfl)) Stream007.part075_ok

theorem part076_ok : part076.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part076 = Stream007.part076 from rfl)) Stream007.part076_ok

theorem part077_ok : part077.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part077 = Stream007.part077 from rfl)) Stream007.part077_ok

theorem part078_ok : part078.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part078 = Stream007.part078 from rfl)) Stream007.part078_ok

theorem part079_ok : part079.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part079 = Stream007.part079 from rfl)) Stream007.part079_ok

theorem part080_ok : part080.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part080 = Stream008.part080 from rfl)) Stream008.part080_ok

theorem part081_ok : part081.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part081 = Stream008.part081 from rfl)) Stream008.part081_ok

theorem part082_ok : part082.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part082 = Stream008.part082 from rfl)) Stream008.part082_ok

theorem part083_ok : part083.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part083 = Stream008.part083 from rfl)) Stream008.part083_ok

theorem part084_ok : part084.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part084 = Stream008.part084 from rfl)) Stream008.part084_ok

theorem part085_ok : part085.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part085 = Stream008.part085 from rfl)) Stream008.part085_ok

theorem part086_ok : part086.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part086 = Stream008.part086 from rfl)) Stream008.part086_ok

theorem part087_ok : part087.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part087 = Stream008.part087 from rfl)) Stream008.part087_ok

theorem part088_ok : part088.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part088 = Stream008.part088 from rfl)) Stream008.part088_ok

theorem part089_ok : part089.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part089 = Stream008.part089 from rfl)) Stream008.part089_ok

theorem part090_ok : part090.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part090 = Stream009.part090 from rfl)) Stream009.part090_ok

theorem part091_ok : part091.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part091 = Stream009.part091 from rfl)) Stream009.part091_ok

theorem part092_ok : part092.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part092 = Stream009.part092 from rfl)) Stream009.part092_ok

theorem part093_ok : part093.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part093 = Stream009.part093 from rfl)) Stream009.part093_ok

theorem part094_ok : part094.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part094 = Stream009.part094 from rfl)) Stream009.part094_ok

theorem part095_ok : part095.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part095 = Stream009.part095 from rfl)) Stream009.part095_ok

theorem part096_ok : part096.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part096 = Stream009.part096 from rfl)) Stream009.part096_ok

theorem part097_ok : part097.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part097 = Stream009.part097 from rfl)) Stream009.part097_ok

theorem part098_ok : part098.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part098 = Stream009.part098 from rfl)) Stream009.part098_ok

theorem part099_ok : part099.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part099 = Stream009.part099 from rfl)) Stream009.part099_ok

theorem part100_ok : part100.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part100 = Stream010.part100 from rfl)) Stream010.part100_ok

theorem part101_ok : part101.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part101 = Stream010.part101 from rfl)) Stream010.part101_ok

theorem part102_ok : part102.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part102 = Stream010.part102 from rfl)) Stream010.part102_ok

theorem part103_ok : part103.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part103 = Stream010.part103 from rfl)) Stream010.part103_ok

theorem part104_ok : part104.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part104 = Stream010.part104 from rfl)) Stream010.part104_ok

theorem part105_ok : part105.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part105 = Stream010.part105 from rfl)) Stream010.part105_ok

theorem part106_ok : part106.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part106 = Stream010.part106 from rfl)) Stream010.part106_ok

theorem part107_ok : part107.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part107 = Stream010.part107 from rfl)) Stream010.part107_ok

theorem part108_ok : part108.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part108 = Stream010.part108 from rfl)) Stream010.part108_ok

theorem part109_ok : part109.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part109 = Stream010.part109 from rfl)) Stream010.part109_ok

theorem part110_ok : part110.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part110 = Stream011.part110 from rfl)) Stream011.part110_ok

theorem part111_ok : part111.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part111 = Stream011.part111 from rfl)) Stream011.part111_ok

theorem part112_ok : part112.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part112 = Stream011.part112 from rfl)) Stream011.part112_ok

theorem part113_ok : part113.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part113 = Stream011.part113 from rfl)) Stream011.part113_ok

theorem part114_ok : part114.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part114 = Stream011.part114 from rfl)) Stream011.part114_ok

theorem part115_ok : part115.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part115 = Stream011.part115 from rfl)) Stream011.part115_ok

theorem part116_ok : part116.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part116 = Stream011.part116 from rfl)) Stream011.part116_ok

theorem part117_ok : part117.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part117 = Stream011.part117 from rfl)) Stream011.part117_ok

theorem part118_ok : part118.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part118 = Stream011.part118 from rfl)) Stream011.part118_ok

theorem part119_ok : part119.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part119 = Stream011.part119 from rfl)) Stream011.part119_ok

theorem part120_ok : part120.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part120 = Stream012.part120 from rfl)) Stream012.part120_ok

theorem part121_ok : part121.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part121 = Stream012.part121 from rfl)) Stream012.part121_ok

theorem part122_ok : part122.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part122 = Stream012.part122 from rfl)) Stream012.part122_ok

theorem part123_ok : part123.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part123 = Stream012.part123 from rfl)) Stream012.part123_ok

theorem part124_ok : part124.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part124 = Stream012.part124 from rfl)) Stream012.part124_ok

theorem part125_ok : part125.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part125 = Stream012.part125 from rfl)) Stream012.part125_ok

theorem part126_ok : part126.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part126 = Stream012.part126 from rfl)) Stream012.part126_ok

theorem part127_ok : part127.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part127 = Stream012.part127 from rfl)) Stream012.part127_ok

theorem part128_ok : part128.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part128 = Stream012.part128 from rfl)) Stream012.part128_ok

theorem part129_ok : part129.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part129 = Stream012.part129 from rfl)) Stream012.part129_ok

theorem part130_ok : part130.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part130 = Stream013.part130 from rfl)) Stream013.part130_ok

theorem part131_ok : part131.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part131 = Stream013.part131 from rfl)) Stream013.part131_ok

theorem part132_ok : part132.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part132 = Stream013.part132 from rfl)) Stream013.part132_ok

theorem part133_ok : part133.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part133 = Stream013.part133 from rfl)) Stream013.part133_ok

theorem part134_ok : part134.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part134 = Stream013.part134 from rfl)) Stream013.part134_ok

theorem part135_ok : part135.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part135 = Stream013.part135 from rfl)) Stream013.part135_ok

theorem part136_ok : part136.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part136 = Stream013.part136 from rfl)) Stream013.part136_ok

theorem part137_ok : part137.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part137 = Stream013.part137 from rfl)) Stream013.part137_ok

theorem part138_ok : part138.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part138 = Stream013.part138 from rfl)) Stream013.part138_ok

theorem part139_ok : part139.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part139 = Stream013.part139 from rfl)) Stream013.part139_ok

theorem part140_ok : part140.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part140 = Stream014.part140 from rfl)) Stream014.part140_ok

theorem part141_ok : part141.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part141 = Stream014.part141 from rfl)) Stream014.part141_ok

theorem part142_ok : part142.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part142 = Stream014.part142 from rfl)) Stream014.part142_ok

theorem part143_ok : part143.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part143 = Stream014.part143 from rfl)) Stream014.part143_ok

theorem part144_ok : part144.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part144 = Stream014.part144 from rfl)) Stream014.part144_ok

theorem part145_ok : part145.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part145 = Stream014.part145 from rfl)) Stream014.part145_ok

theorem part146_ok : part146.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part146 = Stream014.part146 from rfl)) Stream014.part146_ok

theorem part147_ok : part147.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part147 = Stream014.part147 from rfl)) Stream014.part147_ok

theorem part148_ok : part148.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part148 = Stream014.part148 from rfl)) Stream014.part148_ok

theorem part149_ok : part149.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part149 = Stream014.part149 from rfl)) Stream014.part149_ok

theorem part150_ok : part150.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part150 = Stream015.part150 from rfl)) Stream015.part150_ok

theorem part151_ok : part151.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part151 = Stream015.part151 from rfl)) Stream015.part151_ok

theorem part152_ok : part152.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part152 = Stream015.part152 from rfl)) Stream015.part152_ok

theorem part153_ok : part153.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part153 = Stream015.part153 from rfl)) Stream015.part153_ok

theorem part154_ok : part154.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part154 = Stream015.part154 from rfl)) Stream015.part154_ok

theorem part155_ok : part155.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part155 = Stream015.part155 from rfl)) Stream015.part155_ok

theorem part156_ok : part156.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part156 = Stream015.part156 from rfl)) Stream015.part156_ok

theorem part157_ok : part157.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part157 = Stream015.part157 from rfl)) Stream015.part157_ok

theorem part158_ok : part158.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part158 = Stream015.part158 from rfl)) Stream015.part158_ok

theorem part159_ok : part159.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part159 = Stream015.part159 from rfl)) Stream015.part159_ok

theorem part160_ok : part160.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part160 = Stream016.part160 from rfl)) Stream016.part160_ok

theorem part161_ok : part161.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part161 = Stream016.part161 from rfl)) Stream016.part161_ok

theorem part162_ok : part162.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part162 = Stream016.part162 from rfl)) Stream016.part162_ok

theorem part163_ok : part163.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part163 = Stream016.part163 from rfl)) Stream016.part163_ok

theorem part164_ok : part164.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part164 = Stream016.part164 from rfl)) Stream016.part164_ok

theorem part165_ok : part165.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part165 = Stream016.part165 from rfl)) Stream016.part165_ok

theorem part166_ok : part166.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part166 = Stream016.part166 from rfl)) Stream016.part166_ok

theorem part167_ok : part167.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part167 = Stream016.part167 from rfl)) Stream016.part167_ok

theorem part168_ok : part168.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part168 = Stream016.part168 from rfl)) Stream016.part168_ok

theorem part169_ok : part169.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part169 = Stream016.part169 from rfl)) Stream016.part169_ok

theorem part170_ok : part170.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part170 = Stream017.part170 from rfl)) Stream017.part170_ok

theorem part171_ok : part171.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part171 = Stream017.part171 from rfl)) Stream017.part171_ok

theorem part172_ok : part172.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part172 = Stream017.part172 from rfl)) Stream017.part172_ok

theorem part173_ok : part173.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part173 = Stream017.part173 from rfl)) Stream017.part173_ok

theorem part174_ok : part174.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part174 = Stream017.part174 from rfl)) Stream017.part174_ok

theorem part175_ok : part175.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part175 = Stream017.part175 from rfl)) Stream017.part175_ok

theorem part176_ok : part176.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part176 = Stream017.part176 from rfl)) Stream017.part176_ok

theorem part177_ok : part177.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part177 = Stream017.part177 from rfl)) Stream017.part177_ok

theorem part178_ok : part178.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part178 = Stream017.part178 from rfl)) Stream017.part178_ok

theorem part179_ok : part179.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part179 = Stream017.part179 from rfl)) Stream017.part179_ok

theorem part180_ok : part180.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part180 = Stream018.part180 from rfl)) Stream018.part180_ok

theorem part181_ok : part181.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part181 = Stream018.part181 from rfl)) Stream018.part181_ok

theorem part182_ok : part182.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part182 = Stream018.part182 from rfl)) Stream018.part182_ok

theorem part183_ok : part183.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part183 = Stream018.part183 from rfl)) Stream018.part183_ok

theorem part184_ok : part184.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part184 = Stream018.part184 from rfl)) Stream018.part184_ok

theorem part185_ok : part185.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part185 = Stream018.part185 from rfl)) Stream018.part185_ok

theorem part186_ok : part186.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part186 = Stream018.part186 from rfl)) Stream018.part186_ok

theorem part187_ok : part187.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part187 = Stream018.part187 from rfl)) Stream018.part187_ok

theorem part188_ok : part188.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part188 = Stream018.part188 from rfl)) Stream018.part188_ok

theorem part189_ok : part189.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part189 = Stream018.part189 from rfl)) Stream018.part189_ok

theorem part190_ok : part190.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part190 = Stream019.part190 from rfl)) Stream019.part190_ok

theorem part191_ok : part191.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part191 = Stream019.part191 from rfl)) Stream019.part191_ok

theorem part192_ok : part192.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part192 = Stream019.part192 from rfl)) Stream019.part192_ok

theorem part193_ok : part193.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part193 = Stream019.part193 from rfl)) Stream019.part193_ok

theorem part194_ok : part194.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part194 = Stream019.part194 from rfl)) Stream019.part194_ok

theorem part195_ok : part195.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part195 = Stream019.part195 from rfl)) Stream019.part195_ok

theorem part196_ok : part196.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part196 = Stream019.part196 from rfl)) Stream019.part196_ok

theorem part197_ok : part197.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part197 = Stream019.part197 from rfl)) Stream019.part197_ok

theorem part198_ok : part198.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part198 = Stream019.part198 from rfl)) Stream019.part198_ok

theorem part199_ok : part199.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part199 = Stream019.part199 from rfl)) Stream019.part199_ok

theorem part200_ok : part200.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part200 = Stream020.part200 from rfl)) Stream020.part200_ok

theorem part201_ok : part201.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part201 = Stream020.part201 from rfl)) Stream020.part201_ok

theorem part202_ok : part202.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part202 = Stream020.part202 from rfl)) Stream020.part202_ok

theorem part203_ok : part203.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part203 = Stream020.part203 from rfl)) Stream020.part203_ok

theorem part204_ok : part204.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part204 = Stream020.part204 from rfl)) Stream020.part204_ok

theorem part205_ok : part205.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part205 = Stream020.part205 from rfl)) Stream020.part205_ok

theorem part206_ok : part206.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part206 = Stream020.part206 from rfl)) Stream020.part206_ok

theorem part207_ok : part207.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part207 = Stream020.part207 from rfl)) Stream020.part207_ok

theorem part208_ok : part208.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part208 = Stream020.part208 from rfl)) Stream020.part208_ok

theorem part209_ok : part209.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part209 = Stream020.part209 from rfl)) Stream020.part209_ok

theorem part210_ok : part210.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part210 = Stream021.part210 from rfl)) Stream021.part210_ok

theorem part211_ok : part211.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part211 = Stream021.part211 from rfl)) Stream021.part211_ok

theorem part212_ok : part212.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part212 = Stream021.part212 from rfl)) Stream021.part212_ok

theorem part213_ok : part213.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part213 = Stream021.part213 from rfl)) Stream021.part213_ok

theorem part214_ok : part214.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part214 = Stream021.part214 from rfl)) Stream021.part214_ok

theorem part215_ok : part215.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part215 = Stream021.part215 from rfl)) Stream021.part215_ok

theorem part216_ok : part216.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part216 = Stream021.part216 from rfl)) Stream021.part216_ok

theorem part217_ok : part217.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part217 = Stream021.part217 from rfl)) Stream021.part217_ok

theorem part218_ok : part218.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part218 = Stream021.part218 from rfl)) Stream021.part218_ok

theorem part219_ok : part219.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part219 = Stream021.part219 from rfl)) Stream021.part219_ok

theorem part220_ok : part220.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part220 = Stream022.part220 from rfl)) Stream022.part220_ok

theorem part221_ok : part221.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part221 = Stream022.part221 from rfl)) Stream022.part221_ok

theorem part222_ok : part222.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part222 = Stream022.part222 from rfl)) Stream022.part222_ok

theorem part223_ok : part223.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part223 = Stream022.part223 from rfl)) Stream022.part223_ok

theorem part224_ok : part224.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part224 = Stream022.part224 from rfl)) Stream022.part224_ok

theorem part225_ok : part225.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part225 = Stream022.part225 from rfl)) Stream022.part225_ok

theorem part226_ok : part226.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part226 = Stream022.part226 from rfl)) Stream022.part226_ok

theorem part227_ok : part227.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part227 = Stream022.part227 from rfl)) Stream022.part227_ok

theorem part228_ok : part228.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part228 = Stream022.part228 from rfl)) Stream022.part228_ok

theorem part229_ok : part229.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part229 = Stream022.part229 from rfl)) Stream022.part229_ok

theorem part230_ok : part230.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part230 = Stream023.part230 from rfl)) Stream023.part230_ok

theorem part231_ok : part231.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part231 = Stream023.part231 from rfl)) Stream023.part231_ok

theorem part232_ok : part232.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part232 = Stream023.part232 from rfl)) Stream023.part232_ok

theorem part233_ok : part233.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part233 = Stream023.part233 from rfl)) Stream023.part233_ok

theorem part234_ok : part234.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part234 = Stream023.part234 from rfl)) Stream023.part234_ok

theorem part235_ok : part235.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part235 = Stream023.part235 from rfl)) Stream023.part235_ok

theorem part236_ok : part236.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part236 = Stream023.part236 from rfl)) Stream023.part236_ok

theorem part237_ok : part237.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part237 = Stream023.part237 from rfl)) Stream023.part237_ok

theorem part238_ok : part238.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part238 = Stream023.part238 from rfl)) Stream023.part238_ok

theorem part239_ok : part239.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part239 = Stream023.part239 from rfl)) Stream023.part239_ok

theorem part240_ok : part240.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part240 = Stream024.part240 from rfl)) Stream024.part240_ok

theorem part241_ok : part241.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part241 = Stream024.part241 from rfl)) Stream024.part241_ok

theorem part242_ok : part242.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part242 = Stream024.part242 from rfl)) Stream024.part242_ok

theorem part243_ok : part243.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part243 = Stream024.part243 from rfl)) Stream024.part243_ok

theorem part244_ok : part244.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part244 = Stream024.part244 from rfl)) Stream024.part244_ok

theorem part245_ok : part245.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part245 = Stream024.part245 from rfl)) Stream024.part245_ok

theorem part246_ok : part246.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part246 = Stream024.part246 from rfl)) Stream024.part246_ok

theorem part247_ok : part247.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part247 = Stream024.part247 from rfl)) Stream024.part247_ok

theorem part248_ok : part248.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part248 = Stream024.part248 from rfl)) Stream024.part248_ok

theorem part249_ok : part249.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part249 = Stream024.part249 from rfl)) Stream024.part249_ok

theorem part250_ok : part250.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part250 = Stream025.part250 from rfl)) Stream025.part250_ok

theorem part251_ok : part251.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part251 = Stream025.part251 from rfl)) Stream025.part251_ok

theorem part252_ok : part252.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part252 = Stream025.part252 from rfl)) Stream025.part252_ok

theorem part253_ok : part253.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part253 = Stream025.part253 from rfl)) Stream025.part253_ok

theorem part254_ok : part254.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part254 = Stream025.part254 from rfl)) Stream025.part254_ok

theorem part255_ok : part255.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part255 = Stream025.part255 from rfl)) Stream025.part255_ok

theorem part256_ok : part256.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part256 = Stream025.part256 from rfl)) Stream025.part256_ok

theorem part257_ok : part257.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part257 = Stream025.part257 from rfl)) Stream025.part257_ok

theorem part258_ok : part258.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part258 = Stream025.part258 from rfl)) Stream025.part258_ok

theorem part259_ok : part259.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part259 = Stream025.part259 from rfl)) Stream025.part259_ok

theorem part260_ok : part260.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part260 = Stream026.part260 from rfl)) Stream026.part260_ok

theorem part261_ok : part261.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part261 = Stream026.part261 from rfl)) Stream026.part261_ok

theorem part262_ok : part262.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part262 = Stream026.part262 from rfl)) Stream026.part262_ok

theorem part263_ok : part263.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part263 = Stream026.part263 from rfl)) Stream026.part263_ok

theorem part264_ok : part264.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part264 = Stream026.part264 from rfl)) Stream026.part264_ok

theorem part265_ok : part265.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part265 = Stream026.part265 from rfl)) Stream026.part265_ok

theorem part266_ok : part266.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part266 = Stream026.part266 from rfl)) Stream026.part266_ok

theorem part267_ok : part267.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part267 = Stream026.part267 from rfl)) Stream026.part267_ok

theorem part268_ok : part268.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part268 = Stream026.part268 from rfl)) Stream026.part268_ok

theorem part269_ok : part269.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part269 = Stream026.part269 from rfl)) Stream026.part269_ok

theorem part270_ok : part270.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part270 = Stream027.part270 from rfl)) Stream027.part270_ok

theorem part271_ok : part271.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part271 = Stream027.part271 from rfl)) Stream027.part271_ok

theorem part272_ok : part272.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part272 = Stream027.part272 from rfl)) Stream027.part272_ok

theorem part273_ok : part273.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part273 = Stream027.part273 from rfl)) Stream027.part273_ok

theorem part274_ok : part274.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part274 = Stream027.part274 from rfl)) Stream027.part274_ok

theorem part275_ok : part275.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part275 = Stream027.part275 from rfl)) Stream027.part275_ok

theorem part276_ok : part276.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part276 = Stream027.part276 from rfl)) Stream027.part276_ok

theorem part277_ok : part277.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part277 = Stream027.part277 from rfl)) Stream027.part277_ok

theorem part278_ok : part278.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part278 = Stream027.part278 from rfl)) Stream027.part278_ok

theorem part279_ok : part279.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part279 = Stream027.part279 from rfl)) Stream027.part279_ok

theorem part280_ok : part280.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part280 = Stream028.part280 from rfl)) Stream028.part280_ok

theorem part281_ok : part281.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part281 = Stream028.part281 from rfl)) Stream028.part281_ok

theorem part282_ok : part282.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part282 = Stream028.part282 from rfl)) Stream028.part282_ok

theorem part283_ok : part283.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part283 = Stream028.part283 from rfl)) Stream028.part283_ok

theorem part284_ok : part284.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part284 = Stream028.part284 from rfl)) Stream028.part284_ok

theorem part285_ok : part285.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part285 = Stream028.part285 from rfl)) Stream028.part285_ok

theorem part286_ok : part286.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part286 = Stream028.part286 from rfl)) Stream028.part286_ok

theorem part287_ok : part287.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part287 = Stream028.part287 from rfl)) Stream028.part287_ok

theorem part288_ok : part288.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part288 = Stream028.part288 from rfl)) Stream028.part288_ok

theorem part289_ok : part289.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part289 = Stream028.part289 from rfl)) Stream028.part289_ok

theorem part290_ok : part290.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part290 = Stream029.part290 from rfl)) Stream029.part290_ok

theorem part291_ok : part291.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part291 = Stream029.part291 from rfl)) Stream029.part291_ok

theorem part292_ok : part292.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part292 = Stream029.part292 from rfl)) Stream029.part292_ok

theorem part293_ok : part293.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part293 = Stream029.part293 from rfl)) Stream029.part293_ok

theorem part294_ok : part294.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part294 = Stream029.part294 from rfl)) Stream029.part294_ok

theorem part295_ok : part295.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part295 = Stream029.part295 from rfl)) Stream029.part295_ok

theorem part296_ok : part296.test checkLeaf=true :=
  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)
    (show part296 = Stream029.part296 from rfl)) Stream029.part296_ok


end Borcea.LowDegreeCover.StagedSmallBank16
