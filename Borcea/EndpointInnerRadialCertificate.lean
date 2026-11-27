import Borcea.EndpointInnerRadialWindow
import Borcea.EndpointBridgeNineteen330

namespace Borcea.InnerRadial
open BorceaVariance FiniteCells QuarticEndpoint.I InnerRatioGrid InnerSignedAnnulus CompactFock

/-- A leaf may use a different probe radius on each determinant or imaginary-drift interval. -/
inductive EndCover (b : Window) (t limit : ℚ) : Interval → Interval → Prop
  | leaf (i d : Interval) (disk : ℚ) (h : TerminalOK b t disk limit i d) : EndCover b t limit i d
  | imag (lo mid hi : ℚ) (d : Interval) :
      EndCover b t limit ⟨lo,mid⟩ d → EndCover b t limit ⟨mid,hi⟩ d → EndCover b t limit ⟨lo,hi⟩ d
  | det (i : Interval) (lo mid hi : ℚ) :
      EndCover b t limit i ⟨lo,mid⟩ → EndCover b t limit i ⟨mid,hi⟩ → EndCover b t limit i ⟨lo,hi⟩

theorem end_sound {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Window) {t limit : ℚ} {im invD : Interval} {r : ℝ}
    (fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)))
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hN : 1<(b.degree.lo:ℝ)) (ht0 : 0≤(t:ℝ)) (ht1 : (t:ℝ)≤1)
    (c : EndCover b t limit im invD)
    (hI : im.Contains |(mean (reciprocalFamily a ζ)).im|)
    (hD : invD.Contains (1/(∏j,‖(a:ℂ)-ζ j‖))) :
    signedTerm z a (mean (reciprocalFamily a ζ)) t/(∏j,‖(a:ℂ)-ζ j‖) ≤ (limit:ℝ) := by
  induction c with
  | leaf j d disk ok => exact terminal_sound hm v ζ hζ b j d fit hR hI hD hN ht0 ht1 ok
  | imag lo mid hi d l u ih₁ ih₂ =>
    rcases le_total |(mean (reciprocalFamily a ζ)).im| (mid:ℝ) with h|h
    · exact ih₁ ⟨hI.1,h⟩ hD
    · exact ih₂ ⟨h,hI.2⟩ hD
  | det i lo mid hi l u ih₁ ih₂ =>
    rcases le_total (1/(∏j,‖(a:ℂ)-ζ j‖)) (mid:ℝ) with h|h
    · exact ih₁ hI ⟨hD.1,h⟩
    · exact ih₂ hI ⟨h,hD.2⟩

theorem origin_log {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {b : Window} {r : ℝ} {L : ℚ} {d : Interval}
    (fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)))
    (hd : d.Contains (1/(∏j,‖(a:ℂ)-ζ j‖))) (hL : L<1024)
    (hA : (b.radius.hi:ℝ)<1) (num : (FockArithmetic.expUp L*d.hi)^2 ≤ b.degree.lo) :
    Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖ ≤ -(L:ℝ) := by
  let n := (m:ℝ)+1
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let B := ‖originProduct (reciprocalFamily a ζ) a 1‖
  have np : 0<n := by positivity
  have dp : 0<D := Finset.prod_pos fun j _=>by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    exact zero_lt_one.trans (by simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have e := median_energy_normalized (by omega : 7≤m+1) z v.total v.median
  simp only [Nat.cast_add,Nat.cast_one] at e
  have ed : ‖(rootPoly z).derivative.eval 0‖ ≤ Real.sqrt n := by
    apply (Real.le_sqrt (norm_nonneg _) np.le).mpr
    apply (div_le_one np).mp
    linarith only [e,sq_nonneg ‖(rootPoly z).eval 0‖]
  have marked := v.derivative_product_at_shift ζ hζ a 1
  rw [mul_one,sub_self,Complex.ofReal_zero] at marked
  rw [marked,norm_mul,fock_marked_derivative v ζ hζ] at ed
  change n*D*B ≤ Real.sqrt n at ed
  have cap : B*Real.sqrt n ≤ 1/D := (le_div_iff₀ dp).mpr (by
    have eq := Real.sq_sqrt np.le
    have hh := mul_le_mul_of_nonneg_right ed (Real.sqrt_nonneg n)
    apply (mul_le_mul_iff_right₀ np).mp
    nlinarith only [hh,eq])
  have de : 0≤(d.hi:ℝ) := (one_div_pos.mpr dp).le.trans hd.2
  have hE := FockArithmetic.expUp_sound L hL
  have en : Real.exp (L:ℝ)*(d.hi:ℝ) ≤ Real.sqrt n :=
    (mul_le_mul_of_nonneg_right hE de).trans
      ((Real.le_sqrt (mul_nonneg ((Real.exp_pos _).le.trans hE) de) np.le).mpr
        ((by exact_mod_cast num : ((FockArithmetic.expUp L:ℝ)*(d.hi:ℝ))^2≤(b.degree.lo:ℝ)).trans fit.degree.1))
  have bp : 0<B := by
    apply norm_pos_iff.mpr
    unfold originProduct QuadraticTangZhang.originProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    have far : 1<‖(a:ℂ)-ζ j‖ := by simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    have hq : ‖reciprocalFamily a ζ j‖≤1 := by
      change ‖((a:ℂ)-ζ j)⁻¹‖≤1
      rw [norm_inv];exact inv_le_one_of_one_le₀ far.le
    intro bad
    have H := congrArg norm (sub_eq_zero.mp bad)
    simp only [Complex.ofReal_one,mul_one,norm_one,norm_mul,Complex.norm_of_nonneg v.radius_pos.le] at H
    linarith only [H,mul_le_of_le_one_right v.radius_pos.le hq,fit.radius.2,hA]
  have dend : 0<(d.hi:ℝ) := (one_div_pos.mpr dp).trans_le hd.2
  change Real.log B ≤ -(L:ℝ)
  rw [Real.log_le_iff_le_exp bp,Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)]
  apply (mul_le_mul_iff_left₀ dend).mp
  nlinarith only [mul_le_mul_of_nonneg_left en bp.le,cap,hd.2]

structure Region where
  radius : Interval
  degree : Interval
  ratio : Interval
  det : Interval
  deriving DecidableEq

def Region.window (g : Region) (S : ℚ) : Window :=
  ⟨g.radius,g.degree,g.ratio,⟨S,1⟩,
    mul (sq g.radius) (mul (sub g.degree (pt 1)) ⟨S,1⟩)⟩

/-- A physical solution is characterized by four compact real coordinates.
The second moment is recovered from the determinant on each region. -/
def Valid (g : Region) : Prop :=
  ∀ {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ),
    ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
    ∀ r : ℝ, (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ) →
    g.radius.Contains a → g.degree.Contains ((m:ℝ)+1) → g.ratio.Contains r →
    g.det.Contains (1/(∏j,‖(a:ℂ)-ζ j‖)) →
    369/500≤secondMoment (reciprocalFamily a ζ) → secondMoment (reciprocalFamily a ζ)≤1 →
    |(mean (reciprocalFamily a ζ)).im|≤1 → False

theorem moment_bound {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (g : Region) (S : ℚ) (e : ℕ) (hA : a≤1) (hd : g.det.Contains (1/(∏j,‖(a:ℂ)-ζ j‖)))
    (hn : g.degree.Contains ((m:ℝ)+1)) (hs : 369/500≤secondMoment (reciprocalFamily a ζ))
    (ok : S≤369/500 ∨ (0<g.det.lo ∧ 1≤g.det.lo*(27/10)^e ∧
        0≤1-S ∧ 2*(e:ℚ)≤(g.degree.lo-1)*(1-S))) :
    (S:ℝ)≤secondMoment (reciprocalFamily a ζ) := by
  rcases ok with h|⟨hp,hpow,hS,he⟩
  · exact (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h : (S:ℝ)≤369/500).trans hs
  let D := ∏j,‖(a:ℂ)-ζ j‖
  have dp : 0<D := Finset.prod_pos fun j _=>by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    exact zero_lt_one.trans (by simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have hn0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have low : 0<(g.det.lo:ℝ) := Rat.cast_pos.mpr hp
  have dcap : D≤1/(g.det.lo:ℝ) := (le_div_iff₀ low).mpr (by
    have h := (le_div_iff₀ dp).mp hd.1
    linarith only [h,mul_comm D (g.det.lo:ℝ)])
  have elog : D≤Real.exp (e:ℝ) := by
    apply dcap.trans
    rw [div_le_iff₀ low,←mul_comm (g.det.lo:ℝ)]
    have ep : (27/10:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have ee := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) ep e
    rw [←Real.exp_nat_mul,mul_one] at ee
    exact (by simpa only [Rat.cast_one,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hpow : (1:ℝ)≤(g.det.lo:ℝ)*(27/10:ℝ)^e).trans
      (mul_le_mul_of_nonneg_left ee low.le)
  have ht := (v.small_signed_trace (by omega) hA ζ hζ).2.2
  rw [fock_marked_derivative v ζ hζ,mul_div_cancel_left₀ _ (by positivity : (m:ℝ)+1≠0)] at ht
  have str := (Real.log_le_iff_le_exp dp).mpr elog
  have hsr : 0≤1-(S:ℝ) := by exact_mod_cast hS
  have he' : 2*(e:ℝ)≤((g.degree.lo:ℝ)-1)*(1-(S:ℝ)) := by exact_mod_cast he
  have he'' := mul_le_mul_of_nonneg_right (show (g.degree.lo:ℝ)-1≤m by linarith only [hn.1]) hsr
  apply (mul_le_mul_iff_right₀ hn0).mp
  change (m:ℝ)*(1-secondMoment (reciprocalFamily a ζ))≤2*Real.log D at ht
  nlinarith only [ht,str,he',he'']

theorem region_row (g : Region) (S L limit : ℚ) (e N J : ℕ)
    (sm : S≤369/500 ∨ (0<g.det.lo ∧ 1≤g.det.lo*(27/10)^e ∧ 0≤1-S ∧
      2*(e:ℚ)≤(g.degree.lo-1)*(1-S)))
    (num : let b := g.window S
      0<N ∧ J≤N ∧ 0<S ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 1<b.degree.lo ∧ b.radius.hi<1 ∧
      L<1024 ∧ (FockArithmetic.expUp L*g.det.hi)^2≤b.degree.lo ∧
      limit+(prefixAmount b.row S L N J:ℚ)/1000000<1)
    (terminalCheck : EndCover (g.window S) (InnerSignedAnnulus.node N J) limit ⟨0,1⟩ g.det) :
    Valid g := by
  intro m hm z i a v ζ hζ r hR ha hn hr hd hs hs1 hi
  let b := g.window S
  obtain ⟨hN,hJ,s0,m0,r0,n1,a1,hL,lg,price⟩ := num
  have hA : a≤1 := ha.2.trans (by exact_mod_cast a1.le)
  have s := moment_bound hm v ζ hζ g S e hA hd hn hs sm
  have si : (⟨S,1⟩:Interval).Contains (secondMoment (reciprocalFamily a ζ)) := ⟨s,by simpa using hs1⟩
  have fit : Fits b a ((m:ℝ)+1) r (secondMoment (reciprocalFamily a ζ)) :=
    ⟨ha,hn,hr,si,mul_mem (sq_mem ha) (mul_mem (sub_mem hn (by simpa using pt_mem 1)) si)⟩
  have hlog := origin_log hm v ζ hζ fit hd hL (by exact_mod_cast a1) lg
  have pr := prefix_price (by omega : 0<m) v ζ hζ b.row (S:=S) (L:=L) hN hJ ha
    (by exact_mod_cast a1) hr (by simpa only [Window.row,add_sub_cancel_right] using fit.mass)
    (Rat.cast_pos.mpr m0) (Rat.cast_pos.mpr r0) (Rat.cast_pos.mpr s0) s rfl hR hlog
  have t0 : 0<(N:ℝ) := by exact_mod_cast hN
  have tt : (InnerSignedAnnulus.node N J:ℝ)≤1 := by
    simp only [InnerSignedAnnulus.node,Rat.cast_div,Rat.cast_natCast]
    exact (div_le_one t0).mpr (by exact_mod_cast hJ)
  have q := end_sound hm v ζ hζ b fit hR (by exact_mod_cast n1)
    (by simp [InnerSignedAnnulus.node];positivity) tt terminalCheck
    ⟨by simpa using abs_nonneg (mean (reciprocalFamily a ζ)).im,by simpa using hi⟩ hd
  have price' := (Rat.cast_lt (K:=ℝ)).mpr price
  push_cast at price'
  dsimp only at pr
  linarith only [pr,q,price']

end Borcea.InnerRadial