import Borcea.EndpointHighDriftRows
import Borcea.EndpointBridgeRadialTraceProbe

namespace Borcea.HighDrift
open BorceaVariance FiniteCells MediumShape

/-- The real reciprocal drift and the radial dispersion on a physical slab. -/
theorem terminal_coordinates {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ))
    (hr : (mean (reciprocalFamily a ζ)).re=ρ*a*s) (b : Slab) (q : Coupon)
    (hb : fits b a s ρ m j (∏k,‖(a:ℂ)-ζ k‖))
    (hfloor : (MediumShape.secondFloor b.box q.trial:ℝ)≤s)
    (hdev : a*s/4≤(∑ j, |‖z j‖-1|)/((m:ℝ)+1))
    (hmp : (0:ℝ)<b.box.degree.lo) (hp : (0:ℝ)≤b.box.ratio.lo)
    (hd : (0:ℝ)<b.lo) :
    |(mean (reciprocalFamily a ζ)).re|≤(coeff b.box:ℝ) ∧
      ∀ _ : radialFloor b.box q b.hi, (q.w:ℝ)≤(∑j, |‖z j‖-1|)/((m:ℝ)+1) := by
  obtain ⟨HB,dlo,dhi⟩ := hb
  let W := (∑j, |‖z j‖-1|)/((m:ℝ)+1)
  let D := ∏k,‖(a:ℂ)-ζ k‖
  let μ := BorceaVariance.mean (reciprocalFamily a ζ)
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have ss : 0≤s := hs.symm ▸ QuadraticTangZhang.secondMoment_nonneg _
  have ha := v.radius_pos
  have norm1 : ‖μ‖≤1 := by
    have hf k : 1<‖(a:ℂ)-ζ k‖ := by
      have hz : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ];simp
      simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hz)
    exact QuadraticTangZhang.norm_meanComplex_le_one hm _ (secondMoment_reciprocal_lt_one hm a ζ hf).le
  have hρ := hp.trans HB.ratio.1
  have hP := hρ.trans HB.ratio.2
  have coeffμ : |μ.re|≤(coeff b.box:ℝ) := by
    unfold coeff;push_cast;apply le_min ((Complex.abs_re_le_norm μ).trans norm1)
    have hμ : μ.re=ρ*a*s := hr
    rw [hμ,abs_of_nonneg (mul_nonneg (mul_nonneg hρ ha.le) ss)]
    have ee := mul_le_mul (mul_le_mul HB.radius.2 HB.ratio.2 hρ (ha.le.trans HB.radius.2)) HB.second.2 ss (mul_nonneg (ha.le.trans HB.radius.2) hP)
    linarith only [ee]
  have floor (g : radialFloor b.box q b.hi) : (q.w:ℝ)≤W := by
    rcases g.2 with hw|⟨du,hh2⟩
    · apply le_trans _ hdev
      have cast := (Rat.cast_le (K:=ℝ)).mpr hw
      push_cast at cast
      have y := mul_le_mul_of_nonneg_left hfloor ha.le
      have t := mul_le_mul_of_nonneg_right HB.radius.1 ss
      have flo0 : 0≤(secondFloor b.box q.trial:ℝ) := by
        unfold secondFloor;push_cast;exact (show (0:ℝ)≤1/(1+(b.box.radius.hi:ℝ))^2 by positivity).trans ((le_max_left _ _).trans (le_max_right _ _))
      nlinarith only [cast,y,mul_le_mul_of_nonneg_right HB.radius.1 flo0]
    · have hdu : (0:ℝ)<b.hi := by exact_mod_cast du
      have di : D≤(b.hi:ℝ) := dhi.elim (fun h=>(ne_of_gt du h).elim) id
      have rho := mul_le_mul HB.ratio.2 HB.second.2 ss hP
      have qq := (Rat.cast_le (K:=ℝ)).mpr hh2
      push_cast at qq
      let c := 1-(b.box.ratio.hi:ℝ)*b.box.second.hi
      have tc : min ((b.box.radius.lo:ℝ)*c) ((b.box.radius.hi:ℝ)*c)≤a*c := by
        rcases le_total 0 c with pos|neg
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right HB.radius.1 pos)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right HB.radius.2 neg)
      have cg := mul_le_mul_of_nonneg_left (sub_le_sub_left rho 1) ha.le
      have md := div_le_div_of_nonneg_left hdu.le hmp HB.degree.1
      have gap : (b.hi:ℝ)/(m:ℝ)≤a-μ.re-q.w := by
        change (q.w:ℝ)+b.hi/b.box.degree.lo≤min ((b.box.radius.lo:ℝ)*c) ((b.box.radius.hi:ℝ)*c) at qq
        change μ.re=ρ*a*s at hr
        dsimp only [c] at tc;dsimp only [c] at qq
        nlinarith only [qq,tc,cg,md,hr]
      have rd := v.real_drift_radial_defect hm ζ hζ
      change (m:ℝ)*(a-μ.re-W)≤D-D⁻¹ at rd
      have dpos : 0≤D := hd.le.trans dlo
      by_contra! bad
      nlinarith only [(div_le_iff₀ mp).mp gap,rd,di,inv_nonneg.mpr dpos,mul_lt_mul_of_pos_left bad mp]
  exact ⟨coeffμ,floor⟩

end Borcea.HighDrift
