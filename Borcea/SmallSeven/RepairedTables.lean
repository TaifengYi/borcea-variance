import Borcea.SmallSeven.Tables

namespace Borcea.LowDegreeCover.SmallSeven.Repaired
open FiniteCells
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def energy78 : DegreeEnergyRow 7 := ⟨(4095/4096),(68720914693/68719476736),by decide +kernel⟩
def energyAt (k : ℕ) : DegreeEnergyRow 7 := (if k<78 then Borcea.LowDegreeCover.SmallSeven.energyAt k else energy78)

private def log1339 : LogRow := ⟨(80170809203/34359738368),(14556056331/17179869184),by decide +kernel⟩
private def log2088 : LogRow := ⟨(180463380909/34359738368),(7123814859/4294967296),by decide +kernel⟩
private def log2193 : LogRow := ⟨(29467307473/4294967296),(132342544371/68719476736),by decide +kernel⟩
private def log2202 : LogRow := ⟨(885963505905/68719476736),(175691175829/68719476736),by decide +kernel⟩
def logAt (k : ℕ) : LogRow := (if k<2031 then (if k<1793 then (if k<1415 then (if k<1340 then (if k<1339 then Borcea.LowDegreeCover.SmallSeven.logAt k else log1339) else (if k<1414 then Borcea.LowDegreeCover.SmallSeven.logAt (k-1) else Borcea.LowDegreeCover.SmallSeven.logAt (k+633))) else (if k<1431 then (if k<1430 then Borcea.LowDegreeCover.SmallSeven.logAt (k-2) else Borcea.LowDegreeCover.SmallSeven.logAt (k+688)) else (if k<1432 then Borcea.LowDegreeCover.SmallSeven.logAt (k+689) else Borcea.LowDegreeCover.SmallSeven.logAt (k-4)))) else (if k<1919 then (if k<1797 then (if k<1794 then Borcea.LowDegreeCover.SmallSeven.logAt (k-1) else Borcea.LowDegreeCover.SmallSeven.logAt (k-5)) else (if k<1798 then Borcea.LowDegreeCover.SmallSeven.logAt (k+198) else Borcea.LowDegreeCover.SmallSeven.logAt (k-5))) else (if k<1923 then (if k<1920 then Borcea.LowDegreeCover.SmallSeven.logAt (k-2) else Borcea.LowDegreeCover.SmallSeven.logAt (k-6)) else (if k<2000 then Borcea.LowDegreeCover.SmallSeven.logAt (k-5) else Borcea.LowDegreeCover.SmallSeven.logAt (k-4))))) else (if k<2113 then (if k<2088 then (if k<2036 then (if k<2032 then Borcea.LowDegreeCover.SmallSeven.logAt k else Borcea.LowDegreeCover.SmallSeven.logAt (k-5)) else (if k<2051 then Borcea.LowDegreeCover.SmallSeven.logAt (k-4) else Borcea.LowDegreeCover.SmallSeven.logAt (k-3))) else (if k<2100 then (if k<2089 then log2088 else Borcea.LowDegreeCover.SmallSeven.logAt (k-4)) else (if k<2101 then Borcea.LowDegreeCover.SmallSeven.logAt (k+8) else Borcea.LowDegreeCover.SmallSeven.logAt (k-5)))) else (if k<2125 then (if k<2123 then (if k<2122 then Borcea.LowDegreeCover.SmallSeven.logAt (k-4) else Borcea.LowDegreeCover.SmallSeven.logAt (k-3)) else (if k<2124 then Borcea.LowDegreeCover.SmallSeven.logAt (k-2) else Borcea.LowDegreeCover.SmallSeven.logAt (k+7))) else (if k<2193 then (if k<2134 then Borcea.LowDegreeCover.SmallSeven.logAt (k-3) else Borcea.LowDegreeCover.SmallSeven.logAt (k-2)) else (if k<2194 then log2193 else (if k<2202 then Borcea.LowDegreeCover.SmallSeven.logAt (k-3) else log2202))))))

def powerAt (k : ℕ) : PowerRow := Borcea.LowDegreeCover.SmallSeven.powerAt k

def pathAt (k : ℕ) : List ℕ := Borcea.LowDegreeCover.SmallSeven.pathAt k

private def mass0 : ℚ := 0
def massAt (k : ℕ) : ℚ := (if k<67 then (if k<65 then (if k<1 then mass0 else Borcea.LowDegreeCover.SmallSeven.massAt (k-1)) else (if k<66 then Borcea.LowDegreeCover.SmallSeven.massAt k else Borcea.LowDegreeCover.SmallSeven.massAt (k-2))) else (if k<69 then (if k<68 then Borcea.LowDegreeCover.SmallSeven.massAt (k-1) else Borcea.LowDegreeCover.SmallSeven.massAt k) else (if k<70 then Borcea.LowDegreeCover.SmallSeven.massAt (k-2) else (if k<80 then Borcea.LowDegreeCover.SmallSeven.massAt (k-1) else Borcea.LowDegreeCover.SmallSeven.massAt k))))

def factorAt (k : ℕ) : ℚ := Borcea.LowDegreeCover.SmallSeven.factorAt k

def tables : SmallTables 7 := ⟨⟨energyAt,logAt,powerAt,(33430481801/17179869184),by decide +kernel⟩,pathAt,massAt,factorAt⟩

end Borcea.LowDegreeCover.SmallSeven.Repaired
