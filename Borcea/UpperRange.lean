import Borcea.MomentChecker

/-! The 194-cell two-point estimate from
`modules/current/exponents/33_20/certificate/moment.py`. -/

namespace Borcea.MomentCertificate

private def spec : MomentTest :=
  ⟨⟨1,33,by decide⟩, ⟨3,5,by decide⟩, ⟨20,13,by decide⟩, ⟨104,165,by decide⟩, ⟨1029,1000,by decide⟩⟩

/-- The source table uses 1/2048 as its endpoint unit. The common checker
uses 1/32768, so only the endpoints require a change of scale. -/
private def rescaledCells := cells.map (fun c => { c with right := 16*c.right })

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem verified : spec.cover 0 rescaledCells = true := by decide +kernel

/-- Two-point ratio for the centered 8/5-moment at exponent 33/20. -/
noncomputable def ratio (x : ℝ) : ℝ :=
  (x*(1-x))^(1/33:ℝ) * (x^(3/5:ℝ)+(1-x)^(3/5:ℝ)) *
    (x^(20/13:ℝ)+(1-x)^(20/13:ℝ))^(104/165:ℝ)

/-- The complete certificate extended by interchanging the two masses. -/
theorem twoPointRatio_lt_unit {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    ratio x < 1029/1000 := by
  simpa only [MomentTest.ratio,spec,PowerFraction.val,Nat.cast_one,Nat.cast_ofNat,ratio] using
    spec.ratio_lt verified (by decide) hx hy

theorem twoPointRatio_lt {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    ratio x < 1029/1000 := twoPointRatio_lt_unit hx (by linarith)

end Borcea.MomentCertificate
