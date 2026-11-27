import Borcea.EndpointBridgeFockRadialTerminal

namespace Borcea.CompactFock.Fifth
open FiniteCells SmallMassGrid

def prefixCost (l A N U : ℚ) (j : ℕ) : ℚ :=
  U*∑k∈Finset.range j,stepFrom l A N U k

def smallImagPrice (l A N T U h : ℚ) (j : ℕ) (k : ℚ) : ℚ :=
  prefixCost l A N U j +
    ordinaryCost l A N (node j) k ⟨T,U⟩ ⟨0,3/4⟩ ⟨-h/l,h/l⟩

def largeImagPrice (l A N M U ε lo hi : ℚ) (j : ℕ) (r : ℚ) : ℚ :=
  prefixCost l A N U j + radialCost l A N M (node j) r (lo-ε)
    ⟨⟨0,3/4*A⟩,⟨-hi,hi⟩⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem degree300_small :
    smallImagPrice (19/100) (1/5) 300 (299*(19/100)^2) (299*(1/5)^2)
      (1/4) 76 (1/10)<1 := by decide +kernel

theorem degree300_first :
    largeImagPrice (19/100) (1/5) 300 300 (299*(1/5)^2) (26/10000)
      (1/4) (3/10) 107 (1/60)<1 := by decide +kernel

theorem degree300_second :
    largeImagPrice (19/100) (1/5) 300 300 (299*(1/5)^2) (26/10000)
      (3/10) (45/100) 100 (1/75)<1 := by decide +kernel

theorem degree300_third :
    largeImagPrice (19/100) (1/5) 300 300 (299*(1/5)^2) (26/10000)
      (45/100) 1 75 (1/150)<1 := by decide +kernel

end Borcea.CompactFock.Fifth
