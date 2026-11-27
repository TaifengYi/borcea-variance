import Borcea.EndpointInnerRadialCertificate
import Borcea.EndpointInnerStageRows

namespace Borcea.InnerRadial
open BorceaVariance FiniteCells

/-- Coordinates used for the low-degree radial comparison. -/
inductive Axis | radius | degree | ratio | det

def Region.left (g : Region) (axis : Axis) (mid : ℚ) : Region :=
  match axis with
  | .radius => { g with radius := ⟨g.radius.lo,mid⟩ }
  | .degree => { g with degree := ⟨g.degree.lo,mid⟩ }
  | .ratio => { g with ratio := ⟨g.ratio.lo,mid⟩ }
  | .det => { g with det := ⟨g.det.lo,mid⟩ }

def Region.right (g : Region) (axis : Axis) (mid : ℚ) : Region :=
  match axis with
  | .radius => { g with radius := ⟨mid,g.radius.hi⟩ }
  | .degree => { g with degree := ⟨mid,g.degree.hi⟩ }
  | .ratio => { g with ratio := ⟨mid,g.ratio.hi⟩ }
  | .det => { g with det := ⟨mid,g.det.hi⟩ }

theorem valid_split (g : Region) (axis : Axis) (mid : ℚ)
    (hl : Valid (g.left axis mid)) (hu : Valid (g.right axis mid)) : Valid g := by
  intro m hm z i a v ζ hζ r re ha hn hr hd hs h1 hi
  cases axis with
  | radius =>
    rcases le_total a (mid:ℝ) with h|h
    · exact hl hm v ζ hζ r re ⟨ha.1,h⟩ hn hr hd hs h1 hi
    · exact hu hm v ζ hζ r re ⟨h,ha.2⟩ hn hr hd hs h1 hi
  | degree =>
    rcases le_total ((m:ℝ)+1) (mid:ℝ) with h|h
    · exact hl hm v ζ hζ r re ha ⟨hn.1,h⟩ hr hd hs h1 hi
    · exact hu hm v ζ hζ r re ha ⟨h,hn.2⟩ hr hd hs h1 hi
  | ratio =>
    rcases le_total r (mid:ℝ) with h|h
    · exact hl hm v ζ hζ r re ha hn ⟨hr.1,h⟩ hd hs h1 hi
    · exact hu hm v ζ hζ r re ha hn ⟨h,hr.2⟩ hd hs h1 hi
  | det =>
    rcases le_total (1/(∏j,‖(a:ℂ)-ζ j‖)) (mid:ℝ) with h|h
    · exact hl hm v ζ hζ r re ha hn hr ⟨hd.1,h⟩ hs h1 hi
    · exact hu hm v ζ hζ r re ha hn hr ⟨h,hd.2⟩ hs h1 hi

/-- Small raw masses in this radius interval were already eliminated by marked Fock tests. -/
theorem valid_small_mass (g : Region) (cap : g.radius.hi ≤ 1/5)
    (hn : 1≤g.degree.hi) (hA : 0≤g.radius.hi)
    (cost : (g.degree.hi-1)*g.radius.hi^2 ≤ 119/10) : Valid g := by
  intro m hm z i a v ζ hζ r re ha hn' hr hd hs h1 hi
  have up : a ≤ 1/5 := ha.2.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr cap)
  have minMass := v.fifth_mass_gt_eleven_nine hm up ζ hζ
  have hmU : (m:ℝ) ≤ (g.degree.hi:ℝ)-1 := by linarith only [hn'.2]
  have hh := mul_le_mul hmU (pow_le_pow_left₀ v.radius_pos.le ha.2 2) (sq_nonneg _) (by exact_mod_cast sub_nonneg.mpr hn)
  exact minMass.not_ge (hh.trans (by simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr cost))

theorem endpoint_of_valid {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {aI nI : Interval} (ha0 : 21/200≤a) (hA : a≤19/50)
    (ha : aI.Contains a) (hn : nI.Contains ((m:ℝ)+1))
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (h : Valid ⟨aI,nI,⟨1/6,9/10⟩,⟨0,1⟩⟩) : False := by
  obtain ⟨r,hlo,hhi,re,hs,h1,_⟩ := v.inner_stage_coordinates hm ζ hζ ha0 hA hdr
  have hfar (j) : 1≤‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have d : 1≤∏j,‖(a:ℂ)-ζ j‖ := Finset.one_le_prod fun j _=> hfar j
  have cap := QuadraticTangZhang.norm_meanComplex_le_one (by omega : 0<m) (reciprocalFamily a ζ) h1
  exact h hm v ζ hζ r re ha hn ⟨by simpa using hlo,by simpa using hhi⟩
    ⟨by simpa using one_div_nonneg.mpr (zero_le_one.trans d),by simpa only [Rat.cast_one,one_div] using inv_le_one_of_one_le₀ d⟩
    hs h1 ((Complex.abs_im_le_norm _).trans cap)

end Borcea.InnerRadial
