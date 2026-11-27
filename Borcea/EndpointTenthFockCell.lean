import Borcea.QuarticIntervals
import Borcea.EndpointFockExp

namespace Borcea.TenthFockCells
open FiniteCells


/-- A time panel and a parameter rectangle use closed rational intervals. -/
abbrev Itv := FiniteCells.Interval

def expUpper (z : ℚ) : ℚ := (FockArithmetic.expUp (z/16))^16

theorem expUpper_sound (z : ℚ) (hz : z<16384) : Real.exp (z:ℝ) ≤ (expUpper z:ℝ) := by
  have he := FockArithmetic.expUp_sound (z/16) (by linarith)
  have H := pow_le_pow_left₀ (Real.exp_pos _).le he 16
  rw [← Real.exp_nat_mul] at H
  push_cast at H
  rw [show (16:ℝ)*((z:ℝ)/16)=z by ring] at H
  simpa [expUpper] using H

def pick (L W : ℚ) := if 2*W≤L then L else W+L^2/(4*W)

def realDrift (J : Itv) : Itv := ⟨J.lo*(5/11),69/100⟩
def imagDrift (X J : Itv) : Itv := ⟨0,J.hi+55/100-2/X.hi⟩

def amplitude (X R B T : Itv) := QuarticEndpoint.I.mag
  ⟨QuarticEndpoint.I.add (QuarticEndpoint.I.pt 1) (QuarticEndpoint.I.mul (QuarticEndpoint.I.mul X T) (QuarticEndpoint.I.add (QuarticEndpoint.I.sub R (QuarticEndpoint.I.pt 1)) T)),
   QuarticEndpoint.I.mul (QuarticEndpoint.I.mul X T) B⟩

def probeExponent (X T : Itv) (k : ℚ) :=
  1+k/10+X.hi*((1-T.lo)^2+k^2)/2

def probe (X R B T : Itv) (k : ℚ) :=
  expUpper (probeExponent X T k) * pick (amplitude X R B T).hi (T.hi/k)/(100*X.lo)

def chord (X J T : Itv) := X.lo*(413/1000*J.lo*T.lo*(1-T.hi))
def cubic (X J T : Itv) :=
  let term := (QuarticEndpoint.I.mul (QuarticEndpoint.I.sub (QuarticEndpoint.I.pt (495/1000)) J) (QuarticEndpoint.I.sq T)).lo
  let g := (realDrift J).lo*T.lo+term-T.hi^3/27
  min (X.lo*g) (X.hi*g)
def gaussian (X J T : Itv) := expUpper (-max (chord X J T) (cubic X J T))

end Borcea.TenthFockCells
