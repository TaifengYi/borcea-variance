import Borcea.LowDegreeGeneralTables

namespace Borcea.LowDegreeCover

structure SmallTables (n : ℕ) extends DegreeTables n where
  paths : ℕ → List ℕ
  masses : ℕ → ℚ
  factors : ℕ → ℚ

end Borcea.LowDegreeCover
