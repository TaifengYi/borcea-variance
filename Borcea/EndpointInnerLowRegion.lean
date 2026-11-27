import Borcea.EndpointInnerLowTerminal

namespace Borcea.InnerRadial
open BorceaVariance FiniteCells QuarticEndpoint.I InnerRatioGrid InnerSignedAnnulus CompactFock

def MomentOK (g : Region) (S t : ℚ) (e : ℕ) : Prop :=
  (S≤369/500 ∨ (0<g.det.lo ∧ 1≤g.det.lo*(27/10)^e ∧
    0≤1-S ∧ 2*(e:ℚ)≤(g.degree.lo-1)*(1-S))) ∨
  (0≤g.ratio.hi ∧ 0<t ∧ t≤1 ∧ g.radius.hi*t≤1 ∧
      g.ratio.hi*g.radius.hi^2*t^2 < (1-t)*(1-g.radius.hi*t) ∧ S≤t^2)

instance (g : Region) (S t : ℚ) (e : ℕ) : Decidable (MomentOK g S t e) := by
  unfold MomentOK; infer_instance

theorem low_moment {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (g : Region) (S t : ℚ) (e : ℕ) {r : ℝ} (ha1 : a≤1) (ha : g.radius.Contains a)
    (hr : g.ratio.Contains r) (re : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hd : g.det.Contains (1/(∏j,‖(a:ℂ)-ζ j‖))) (hn : g.degree.Contains ((m:ℝ)+1))
    (hs : 369/500≤secondMoment (reciprocalFamily a ζ)) (ok : MomentOK g S t e) :
    (S:ℝ)≤secondMoment (reciprocalFamily a ζ) := by
  rcases ok with h|⟨hr0,ht,ht1,hat,hc,hS⟩
  · exact moment_bound hm v ζ hζ g S e ha1 hd hn hs h
  · have hμ : (mean (reciprocalFamily a ζ)).re≤(g.ratio.hi:ℝ)*a*secondMoment (reciprocalFamily a ζ) := by
      rw [re]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 v.radius_pos.le)
        (QuadraticTangZhang.secondMoment_nonneg _)
    have floor := v.ratio_second_moment_floor (by omega) ζ hζ ha.2 (u:=(g.ratio.hi:ℝ)) (t:=(t:ℝ))
      (Rat.cast_nonneg.mpr hr0) (Rat.cast_pos.mpr ht) (by exact_mod_cast ht1)
      (by exact_mod_cast hat) (by exact_mod_cast hc) hμ
    exact (show (S:ℝ)≤(t:ℝ)^2 by exact_mod_cast hS).trans floor

theorem low_region_row (g : Region) (S L limit t : ℚ) (e N J : ℕ)
    (sm : MomentOK g S t e)
    (num : let b := g.window S
      0<N ∧ J≤N ∧ 0<S ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 1<b.degree.lo ∧ b.radius.hi<1 ∧
      L<1024 ∧ (FockArithmetic.expUp L*g.det.hi)^2≤b.degree.lo ∧
      limit+(prefixAmount b.row S L N J:ℚ)/1000000<1)
    (terminalCheck : LowEnd (g.window S) (InnerSignedAnnulus.node N J) limit g.det ⟨0,1⟩) : Valid g := by
  intro m hm z i a v ζ hζ r hR ha hn hr hd hs hs1 hi
  let b := g.window S
  obtain ⟨hN,hJ,s0,m0,r0,n1,a1,hL,lg,price⟩ := num
  have hA : a≤1 := ha.2.trans (by exact_mod_cast a1.le)
  have s := low_moment hm v ζ hζ g S t e hA ha hr hR hd hn hs sm
  have si : (⟨S,1⟩:Interval).Contains (secondMoment (reciprocalFamily a ζ)) := ⟨s,by simpa using hs1⟩
  have fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)) :=
    ⟨ha,hn,hr,si,mul_mem (sq_mem ha) (mul_mem (sub_mem hn (by simpa using pt_mem 1)) si)⟩
  have hlog := origin_log hm v ζ hζ fit hd hL (by exact_mod_cast a1) lg
  have pr := prefix_price (by omega : 0<m) v ζ hζ b.row (S:=S) (L:=L) hN hJ ha
    (by exact_mod_cast a1) hr (by simpa only [Window.row,add_sub_cancel_right] using fit.mass)
    (Rat.cast_pos.mpr m0) (Rat.cast_pos.mpr r0) (Rat.cast_pos.mpr s0) s rfl hR hlog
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
  linarith only [pr,q,price']

end Borcea.InnerRadial
