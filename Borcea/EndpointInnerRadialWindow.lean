import Borcea.EndpointInnerSignedPrefixPrice
import Borcea.EndpointInnerSignedRadialTerminal
import Borcea.EndpointInnerStagePhysics

namespace Borcea.InnerRadial
open BorceaVariance FiniteCells QuarticEndpoint.I InnerRatioGrid InnerSignedAnnulus CompactFock

/-- Physical coordinates for a truncated signed-primitive test. The determinant
is stored reciprocally, including arbitrarily large critical-distance products. -/
structure Window where
  radius : Interval
  degree : Interval
  ratio : Interval
  moment : Interval
  mass : Interval
  deriving DecidableEq

def Window.row (b : Window) : Row := ⟨b.radius,b.ratio,b.mass⟩

def reBox (b : Window) := mul (mul b.ratio b.radius) b.moment

def driftBox (b : Window) (h : ℚ) : CBox := ⟨reBox b,⟨-h,h⟩⟩

/-- The imaginary coordinate is an absolute value. Its sign disappears on
squaring the distance to the real mark. -/
def clearance (b : Window) (im invD : Interval) : ℚ :=
  if 0 < invD.lo then
    max 0 ((mag ⟨sub b.radius (reBox b), im⟩).lo -
      (1/invD.lo-invD.lo)/(b.degree.lo-1))
  else 0

structure Sample where
  panels : ℕ
  stop : ℕ
  disk : ℚ
  deriving DecidableEq

def time (p : Sample) := InnerSignedAnnulus.node p.panels p.stop

def terminal (b : Window) (t disk : ℚ) (im invD : Interval) : ℚ :=
  invD.hi * Radial.radialCost b.radius.lo b.radius.hi b.degree.lo b.degree.hi
    t disk (clearance b im invD) (driftBox b im.hi)

def TerminalOK (b : Window) (t disk limit : ℚ) (im invD : Interval) : Prop :=
  0<disk ∧ b.radius.hi*(1-t)+disk≤3/25 ∧
  Radial.radialExponent b.radius.hi b.degree.lo b.degree.hi t disk (clearance b im invD)<256 ∧
  terminal b t disk im invD ≤ limit

instance (b : Window) (t disk limit : ℚ) (im invD : Interval) : Decidable (TerminalOK b t disk limit im invD) := by
  unfold TerminalOK
  infer_instance

structure Fits (b : Window) (a n r s : ℝ) : Prop where
  radius : b.radius.Contains a
  degree : b.degree.Contains n
  ratio : b.ratio.Contains r
  moment : b.moment.Contains s
  mass : b.mass.Contains (a^2*((n-1)*s))

theorem clearance_sound {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Window) (im invD : Interval) {r : ℝ}
    (fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hI : im.Contains |(mean (reciprocalFamily a ζ)).im|)
    (hD : invD.Contains (1/(∏j,‖(a:ℂ)-ζ j‖)))
    (hN : 1<(b.degree.lo:ℝ)) :
    0≤(clearance b im invD:ℝ) ∧
    (clearance b im invD:ℝ)≤(∑j,|‖z j‖-1|)/((m:ℝ)+1) := by
  let μ := mean (reciprocalFamily a ζ)
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hOne : 1≤D := by
    apply Finset.one_le_prod
    intro j _
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have dp : 0<D := zero_lt_one.trans_le hOne
  have w0 : 0≤ω := div_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
  unfold clearance
  split_ifs with pos
  · have ip : 0<(invD.lo:ℝ) := by exact_mod_cast pos
    have hd := hD.1
    change (invD.lo:ℝ) ≤ 1/D at hd
    have cap : D≤1/(invD.lo:ℝ) := (le_div_iff₀ ip).mpr (by
      have h := (le_div_iff₀ dp).mp hd
      linarith only [h,mul_comm D (invD.lo:ℝ)])
    have re : (reBox b).Contains μ.re := by
      rw [show μ.re=r*a*secondMoment (reciprocalFamily a ζ) from hR]
      exact mul_mem (mul_mem fit.ratio fit.radius) fit.moment
    have maglo := (mag_mem (z:=⟨sub b.radius (reBox b),im⟩)
      (a:=⟨a-μ.re,|μ.im|⟩) ⟨sub_mem fit.radius re,hI⟩).1
    have eq : ‖(⟨a-μ.re,|μ.im|⟩:ℂ)‖=‖(a:ℂ)-(starRingEnd ℂ) μ‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [Complex.sq_norm,Complex.normSq_apply]
    rw [eq] at maglo
    have dc : 0≤D-D⁻¹ := by
      have hd1 := inv_le_one_of_one_le₀ hOne
      linarith only [hOne,hd1]
    have diff : D-D⁻¹ ≤ 1/(invD.lo:ℝ)-(invD.lo:ℝ) := sub_le_sub cap (by simpa only [one_div] using hd)
    have ee := div_le_div₀ (dc.trans diff) diff
      (sub_pos.mpr hN) (show (b.degree.lo:ℝ)-1≤m by linarith only [fit.degree.1])
    have wd := v.reciprocal_drift_radial_deviation hm0 ζ hζ
    change max 0 (‖(a:ℂ)-(starRingEnd ℂ) μ‖-(D-D⁻¹)/(m:ℝ))≤ω at wd
    push_cast
    exact ⟨le_max_left ..,max_le w0 ((sub_le_sub maglo ee).trans ((le_max_right ..).trans wd))⟩
  · simpa using And.intro (le_refl (0:ℝ)) w0

theorem terminal_sound {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Window) {t disk limit : ℚ} (im invD : Interval) {r : ℝ}
    (fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hI : im.Contains |(mean (reciprocalFamily a ζ)).im|)
    (hD : invD.Contains (1/(∏j,‖(a:ℂ)-ζ j‖)))
    (hN : 1<(b.degree.lo:ℝ)) (ht0 : 0≤(t:ℝ)) (ht1 : (t:ℝ)≤1)
    (check : TerminalOK b t disk limit im invD) :
    signedTerm z a (mean (reciprocalFamily a ζ)) t/(∏j,‖(a:ℂ)-ζ j‖) ≤ (limit:ℝ) := by
  let μ := mean (reciprocalFamily a ζ)
  obtain ⟨hd,hwr,hE,hcost⟩ := check
  have hw := clearance_sound hm v ζ hζ b im invD fit hR hI hD hN
  have re : (reBox b).Contains μ.re := by
    rw [show μ.re=r*a*secondMoment (reciprocalFamily a ζ) from hR]
    exact mul_mem (mul_mem fit.ratio fit.radius) fit.moment
  have hh := abs_le.mp hI.2
  have box : (driftBox b im.hi).Contains μ := ⟨re,by simpa only [driftBox,Interval.Contains,Rat.cast_neg] using hh⟩
  have price := Radial.signed_radial_cost hm v μ fit.radius.1 fit.radius.2 (by linarith only [hN])
    fit.degree.1 fit.degree.2 box ht0 ht1 (Rat.cast_pos.mpr hd)
    (by simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr hwr) hw.1 hw.2 hE
  have nn : 0≤signedTerm z a μ t := div_nonneg (norm_nonneg _) (by positivity)
  have dp : 0≤1/(∏j,‖(a:ℂ)-ζ j‖) := by positivity
  have prod := mul_le_mul hD.2 price nn (dp.trans hD.2)
  rw [div_eq_mul_one_div,mul_comm]
  exact prod.trans (by simpa only [terminal,Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr hcost)

end Borcea.InnerRadial