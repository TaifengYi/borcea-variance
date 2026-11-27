import Borcea.EndpointInnerLowQuadrature
import Borcea.EndpointInnerLowRegion

namespace Borcea.InnerRadial
open BorceaVariance FiniteCells QuarticEndpoint.I InnerRatioGrid InnerSignedAnnulus CompactFock

theorem coupled_row_sound (g : Region) (S L limit t : ℚ) (e N J total : ℕ)
    (sm : MomentOK g S t e)
    (num : let b := g.window S
      0<N ∧ J≤N ∧ 0<S ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 1<b.degree.lo ∧ b.radius.hi<1 ∧
      0≤L ∧ L<1024 ∧ (FockArithmetic.expUp L*g.det.hi)^2≤b.degree.lo ∧
      limit+(total:ℚ)/1000000<1)
    (sum : massPrefix (g.window S).row S L N J ≤ total)
    (terminalCheck : LowEnd (g.window S) (InnerSignedAnnulus.node N J) limit g.det ⟨0,1⟩) : Valid g := by
  intro m hm z i a v ζ hζ r hR ha hn hr hd hs hs1 hi
  let b := g.window S
  obtain ⟨hN,hJ,s0,m0,r0,n1,a1,L0,hL,lg,price⟩ := num
  have hA : a≤1 := ha.2.trans (by exact_mod_cast a1.le)
  have s := low_moment hm v ζ hζ g S t e hA ha hr hR hd hn hs sm
  have si : (⟨S,1⟩:Interval).Contains (secondMoment (reciprocalFamily a ζ)) := ⟨s,by simpa using hs1⟩
  have fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)) :=
    ⟨ha,hn,hr,si,mul_mem (sq_mem ha) (mul_mem (sub_mem hn (by simpa using pt_mem 1)) si)⟩
  have hlog := origin_log hm v ζ hζ fit hd hL (by exact_mod_cast a1) lg
  have pr := mass_prefix_price (by omega : 0<m) v ζ hζ b.row (S:=S) (L:=L) hN hJ ha
    (by exact_mod_cast a1) hr (by simpa only [Window.row,add_sub_cancel_right] using fit.mass)
    (Rat.cast_pos.mpr m0) (Rat.cast_pos.mpr r0) (Rat.cast_pos.mpr s0) s rfl hR hlog (Rat.cast_nonneg.mpr L0)
  have tn : 0<(N:ℝ) := by exact_mod_cast hN
  have tt : (InnerSignedAnnulus.node N J:ℝ)≤1 := by
    simp only [InnerSignedAnnulus.node,Rat.cast_div,Rat.cast_natCast]
    exact (div_le_one tn).mpr (by exact_mod_cast hJ)
  have q := low_end_sound hm v ζ hζ b fit hR (by exact_mod_cast n1)
    (by simp [InnerSignedAnnulus.node];positivity) tt terminalCheck
    ⟨by simpa using abs_nonneg (mean (reciprocalFamily a ζ)).im,by simpa using hi⟩ hd
  have price' := (Rat.cast_lt (K:=ℝ)).mpr price
  push_cast at price'
  dsimp only at pr
  have sc : (massPrefix b.row S L N J:ℝ) ≤ (total:ℝ) := by exact_mod_cast sum
  linarith only [pr,q,price',sc]

theorem MassCovered.valid {g : Region} (h : MassCovered g) : Valid g := by
  induction h with
  | row g S L limit t e N J total sm num sum term =>
    exact @coupled_row_sound g S L limit t e N J total sm num sum term
  | split g axis mid l u ih₁ ih₂ => exact @valid_split g axis mid ih₁ ih₂
  | checked g h => exact h

end Borcea.InnerRadial
