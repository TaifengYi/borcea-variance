import Borcea.EndpointArchiveThirteen
import Borcea.EndpointArchiveSymbolReceipts

namespace Borcea

/-- The large-radius exterior obstruction holds at every degree from 300. -/
theorem EndpointViolation.radius_lt_thirteen_300 {n : ℕ} (hn : 300≤n) {z : Fin n→ℂ}
    {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<13 :=
  V.radius_lt_thirteen_300_of_archive_symbols hn ArchiveSymbol.receipts

end Borcea
