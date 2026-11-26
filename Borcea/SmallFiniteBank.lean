import Borcea.SmallFiniteChecks
import Borcea.FastCover

namespace Borcea.LowDegreeCover
open FiniteCells FastCover

/-- A tree can point at overlapping valid regions. Each region's analytic
    inequality is proved once, regardless of the number of references. -/
theorem SmallCovered.of_bank {m : ℕ} (hm : 7≤m+1) (hn : m+1≤23)
    (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (bank : Bank) (rows : bank.test (smallFiniteChecks tbl ord crit) = true)
    (t : Tree) (b : Region)
    (footprint : FastCover.check (fun i => (bank.get i).region) t b = true) :
    SmallCovered m b.val := by
  intro w hz hv hf center hc within
  obtain ⟨i,hi⟩ := FastCover.covered _ t footprint within
  exact SmallCovered.of_finiteChecks hm hn tbl ord crit (.leaf (bank.get i).hint) _
    (bank.valid rows i) w hz hv hf center hc hi

end Borcea.LowDegreeCover
