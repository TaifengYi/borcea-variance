import Borcea.EndpointArchiveFiveThousand
import Borcea.EndpointArchiveSymbolReceipts

namespace Borcea

/-- Every strict endpoint violation has marked radius below six from degree five thousand. -/
theorem EndpointViolation.radius_lt_six_5000 {n : ℕ} (hn : 5000≤n) {z : Fin n→ℂ}
    {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<6 :=
  V.radius_lt_six_5000_of_archive_symbols hn ArchiveSymbol.receipts

end Borcea
