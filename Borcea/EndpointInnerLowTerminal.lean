import Borcea.EndpointInnerLowRadialCover

namespace Borcea.InnerRadial
open BorceaVariance FiniteCells QuarticEndpoint.I InnerRatioGrid InnerSignedAnnulus CompactFock

def rawMass (b : Window) := mul (sub b.degree (pt 1)) (sq b.radius)

def ordinary (b : Window) (t disk : ℚ) (im invD : Interval) :=
  invD.hi * ordinaryCost b.radius.lo b.radius.hi b.degree.lo t disk (rawMass b)
    (mul b.ratio b.moment) ⟨-im.hi/b.radius.lo,im.hi/b.radius.lo⟩

def OrdinaryOK (b : Window) (t disk limit : ℚ) (im invD : Interval) : Prop :=
  0<b.radius.lo ∧ 0<disk ∧ b.radius.hi ≤ 1 ∧ b.radius.hi*(1-t+disk)≤6/25 ∧
  ordinaryExponent b.radius.lo b.radius.hi (rawMass b).hi t disk < 256 ∧
  ordinary b t disk im invD ≤ limit

instance (b : Window) (t disk limit : ℚ) (im invD : Interval) : Decidable (OrdinaryOK b t disk limit im invD) := by
  unfold OrdinaryOK;infer_instance

theorem ordinary_bound {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Window) {t disk limit : ℚ} {im invD : Interval} {r : ℝ}
    (fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hI : im.Contains |(mean (reciprocalFamily a ζ)).im|)
    (hD : invD.Contains (1/(∏j,‖(a:ℂ)-ζ j‖)))
    (hN : 1<(b.degree.lo:ℝ)) (ht0 : 0≤(t:ℝ)) (ht1 : (t:ℝ)≤1)
    (h : OrdinaryOK b t disk limit im invD) :
    signedTerm z a (mean (reciprocalFamily a ζ)) t/(∏j,‖(a:ℂ)-ζ j‖)≤(limit:ℝ) := by
  obtain ⟨hl,hd,hA,hws,hE,hprice⟩ := h
  let μ := mean (reciprocalFamily a ζ)
  have hM : (rawMass b).Contains ((m:ℝ)*a^2) := by
    have one : (pt 1).Contains (1:ℝ) := by simpa using pt_mem 1
    simpa only [rawMass,add_sub_cancel_right] using mul_mem (sub_mem fit.degree one) (sq_mem fit.radius)
  have hr : (mul b.ratio b.moment).Contains (μ.re/a) := by
    rw [show μ.re/a = r*secondMoment (reciprocalFamily a ζ) by
      rw [show μ.re=r*a*secondMoment (reciprocalFamily a ζ) from hR]; field_simp [v.radius_pos.ne']]
    exact mul_mem fit.ratio fit.moment
  have hi : (⟨-im.hi/b.radius.lo,im.hi/b.radius.lo⟩:Interval).Contains (μ.im/a) := by
    have hh : |μ.im/a|≤(im.hi:ℝ)/(b.radius.lo:ℝ) := by
      rw [abs_div,abs_of_pos v.radius_pos]
      exact div_le_div₀ ((abs_nonneg _).trans hI.2) hI.2 (Rat.cast_pos.mpr hl) fit.radius.1
    simpa only [Interval.Contains,Rat.cast_div,Rat.cast_neg,neg_div] using abs_le.mp hh
  have bound := signed_ordinary_cost hm v μ fit.radius.1 fit.radius.2 ((Rat.cast_le (K:=ℝ)).mpr hA |>.trans_eq (by simp))
    (zero_lt_one.trans hN) fit.degree.1 hM hr hi ht0 ht1 (Rat.cast_pos.mpr hd)
    (by simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hws) hE
  have nn : 0≤signedTerm z a μ t := div_nonneg (norm_nonneg _) (by positivity)
  have dp : 0≤1/(∏j,‖(a:ℂ)-ζ j‖) := by positivity
  have prod := mul_le_mul hD.2 bound nn (dp.trans hD.2)
  rw [div_eq_mul_one_div,mul_comm]
  exact prod.trans (by simpa only [ordinary,Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr hprice)

/-- Each imaginary-drift subinterval chooses either the radial or the ordinary Fock disk. -/
inductive LowEnd (b : Window) (t limit : ℚ) (d : Interval) : Interval → Prop
  | radial (i : Interval) (disk : ℚ) (h : TerminalOK b t disk limit i d) : LowEnd b t limit d i
  | ordinary (i : Interval) (disk : ℚ) (h : OrdinaryOK b t disk limit i d) : LowEnd b t limit d i
  | split (lo mid hi : ℚ) :
      LowEnd b t limit d ⟨lo,mid⟩ → LowEnd b t limit d ⟨mid,hi⟩ → LowEnd b t limit d ⟨lo,hi⟩

theorem low_end_sound {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Window) {t limit : ℚ} {im invD : Interval} {r : ℝ}
    (fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hN : 1<(b.degree.lo:ℝ)) (ht0 : 0≤(t:ℝ)) (ht1 : (t:ℝ)≤1)
    (c : LowEnd b t limit invD im) (hI : im.Contains |(mean (reciprocalFamily a ζ)).im|)
    (hD : invD.Contains (1/(∏j,‖(a:ℂ)-ζ j‖))) :
    signedTerm z a (mean (reciprocalFamily a ζ)) t/(∏j,‖(a:ℂ)-ζ j‖)≤(limit:ℝ) := by
  induction c with
  | radial j disk ok => exact terminal_sound hm v ζ hζ b j invD fit hR hI hD hN ht0 ht1 ok
  | ordinary j disk ok => exact ordinary_bound hm v ζ hζ b fit hR hI hD hN ht0 ht1 ok
  | split lo mid hi l u ih₁ ih₂ =>
    rcases le_total |(mean (reciprocalFamily a ζ)).im| (mid:ℝ) with h|h
    · exact ih₁ ⟨hI.1,h⟩
    · exact ih₂ ⟨h,hI.2⟩

end Borcea.InnerRadial
