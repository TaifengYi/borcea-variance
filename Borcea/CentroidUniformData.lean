import Borcea.CentroidUniformChecker

namespace Borcea.FiniteExclusions.UniformCover

def lowerProductTree : FiniteCells.Tree := centroidTree%
  "50938 59030 62433 64019 63235 63928 63389 a s a 64405 64597 64751 64640 a s 64553 a s 64333 64080 a 64358 s"
  "a 64745 64633 a 64739 64626 a s 64536 a 64732 64720 64663 a s 64618 a 64717 64660 a 64714 64656 a s"
  "64611 a s 64500 64376 a 64491 64367 a s a s 64338 64272 64007 a s a s 63872 63314 a 63817 63726"
  "63432 a s 63240 a s a s 63052 61883 a 62875 62619 61961 a s 61621 a s a s 61675 59441 a"
  "61031 60709 s 58425 a s a s 59030 57279 a 57988 56730 s 53149 a s a s 50938 39590 50938 45879 48589"
  "s a s a 53843 50281 a 47995 42652 a s 48640 40190 s a s a"

def lowerProductDomain : FiniteCells.Cell := ⟨⟨3/16,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerProduct_accepted : accepts false lowerProductTree lowerProductDomain = true := by decide +kernel

def upperProductTree : FiniteCells.Tree := centroidTree%
  "50938 59030 62433 64019 F a 64019 63576 a r F 64352 F a 64352 63853 a r F F a 64313 64246 F"
  "a 63952 r s 63797 a r s 63436 F s a r s 62780 F s a 63458 63458 63436 63228 F a"
  "62257 r s a 60757 r s 62780 62268 F a 60757 r s a r s 61171 F a 61171 58924 a r"
  "F 60443 60079 s F a r s a 56759 56759 F 43351 43351 C r s a r s 56759 56759 56759 F"
  "51163 r s a 43351 43351 C 31731 31731 C r s a r s 43351 43351 31731 31731 C r s 31731 31731"
  "C r s a r s a r s a r s 59030 56979 a 56759 r 57503 F s F a 56759 55021"
  "F s F a 43351 43351 31731 F C r s 31731 F s a r s 43351 F s a r s 52698"
  "F 43351 F s F a r s a r s a s 50938 39590 50938 45879 48514 s a F r s a"
  "53582 50069 a 53582 50069 a r F 47604 F s F a r s 48466 F s a s a"

def upperProductDomain : FiniteCells.Cell := ⟨⟨1/4,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperProduct_accepted : accepts true upperProductTree upperProductDomain = true := by decide +kernel

end Borcea.FiniteExclusions.UniformCover
