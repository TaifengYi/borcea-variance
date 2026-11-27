import Borcea.EndpointMiddleScaledHalf
import Borcea.EndpointBridgeLogInterpolation
import Borcea.EndpointBridgeHalfDecay
import Borcea.EndpointCompactDirectCells
import Borcea.QuarticIntervals

namespace Borcea.InnerRatioGrid
open BorceaVariance MeasureTheory Set FiniteCells QuarticEndpoint.I

/-- Here the three boxes enclose the radius, the ratio of real drift to
scaled reciprocal second moment, and the mass m a² s. -/
structure Row where
  radius : Interval
  ratio : Interval
  mass : Interval
  deriving DecidableEq

def curvature (b : Row) := b.radius.hi/(3*(1-b.radius.hi)^2)

def signedPhase (b : Row) (t : Interval) : Interval :=
  let u := mul b.radius t
  let j := mul (mul (pt 2) (add (pt 1) b.radius)) b.ratio
  let k := sub (sub (pt (1/2)) j) (mul (pt (17/24)) u)
  sub (mul (mul b.mass t) (add b.ratio (mul k t))) (mul (pt (5/2)) u)

def logPhase (b : Row) (L : ℚ) (t : Interval) : Interval :=
  add (mul (pt L) (sq t)) (mul (mul (mul b.mass t) (sub (pt 1) t))
    (sub b.ratio (mul (pt (curvature b)) t)))

def tailPhase (b : Row) (t : Interval) : Interval :=
  mul (pt (1/5)) (mul (mul b.mass t) (sub t (mul (pt 2) b.ratio)))

def expCap (K z : ℚ) : ℚ :=
  if 0≤z then min 3 (K*SmallMassGrid.negExp z) else 3

def panel (b : Row) (L : ℚ) (t : Interval) : ℚ :=
  min (expCap 1 (signedPhase b t).lo)
    (min (expCap (1/(1-b.radius.hi)) (logPhase b L t).lo) (expCap 3 (tailPhase b t).lo))

def unitNode (j : ℕ) : ℚ := j/64

def price (b : Row) (L : ℚ) : ℚ :=
  b.mass.hi * ∑ j∈Finset.range 64,
    ((2*j+1:ℕ):ℚ)/(2*64^2)*panel b L ⟨unitNode j,unitNode (j+1)⟩

private theorem expCap_sound {g Y E : ℝ} {K z : ℚ} (hY : 0≤Y) (hK : 0≤(K:ℝ))
    (hz : (z:ℝ)≤E) (h : g≤Y*((K:ℝ)*Real.exp (-E))) (hcap : g≤Y*3) :
    g≤Y*(expCap K z:ℝ) := by
  unfold expCap
  split_ifs with hpos
  · rw [Rat.cast_min,Rat.cast_ofNat,Rat.cast_mul,mul_min_of_nonneg _ _ hY]
    exact le_min hcap (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (neg_le_neg hz)).trans (SmallMassGrid.negExp_sound z hpos)) hK) hY))
  · simpa only [Rat.cast_ofNat] using hcap

theorem panel_sound {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) (L : ℚ) (T : Interval) {ρ Y t : ℝ}
    (ha : b.radius.Contains a) (hρ : b.ratio.Contains ρ) (hY : b.mass.Contains Y) (ht : T.Contains t)
    (hA : (b.radius.hi:ℝ)≤1/2) (ht0 : 0≤t) (ht1 : t≤1)
    (hYe : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ)))
    (hρe : (mean (reciprocalFamily a ζ)).re=ρ*a*secondMoment (reciprocalFamily a ζ))
    (hlog : Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(L:ℝ)) :
    a^2*directMajorant (reciprocalFamily a ζ) a t ≤ Y*(panel b L T:ℝ) := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let J := ∑j,(q j).im^2
  have hp := v.radius_pos
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hw : 0≤W := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hW : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm q
  have hYW : Y=a^2*W := by rw [hW];exact hYe
  have hY0 : 0≤Y := hYW ▸ mul_nonneg (sq_nonneg _) hw
  have hR0 : R=(m:ℝ)*(mean q).re := by change R=(m:ℝ)*(R/(m:ℝ));field_simp
  have hR : R=ρ*a*W := by rw [hW,hR0]; change _*(mean (reciprocalFamily a ζ)).re=_; rw [hρe]; ring
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  obtain ⟨_,_,_,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  rw [Complex.re_sum] at hj
  change a*J≤2*(1+a)*R at hj
  have hj' : J≤(2*(1+a)*ρ)*W := by
    apply (mul_le_mul_iff_right₀ hp).mp; rw [hR] at hj; nlinarith only [hj]
  have hu := mul_nonneg hp.le ht0
  have hua := mul_le_of_le_one_right hp.le ht1
  have huA := hua.trans (ha.2.trans hA)
  have hf := v.segment_factor_budget hm ζ hζ hu hua
  have heq : directMajorant q a t = directMajorant q (a*t) 1 := by simp [directMajorant,Complex.ofReal_mul]
  have hmean : factorMean q (a*t) 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmR,q] using hf
  have hcap : a^2*directMajorant q a t ≤ Y*3 := by
    have h := ScaledDrift.deleted_mean_exp hm q (a*t) 1
    have e := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) m) (sub_nonpos.mpr hmean))
    rw [←hW] at h
    rw [heq,hYW,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (by linarith only [e]) hw)) (sq_nonneg _)
  rw [panel,Rat.cast_min,Rat.cast_min,mul_min_of_nonneg _ _ hY0,mul_min_of_nonneg _ _ hY0]
  refine le_min ?_ (le_min ?_ ?_)
  · let C := 2*(1+a)*ρ
    let E := Y*t*(ρ+(1/2-C-17/24*(a*t))*t)-5/2*(a*t)
    have hE : (signedPhase b T).Contains E := by
      unfold signedPhase
      dsimp only [E,C]
      exact sub_mem (mul_mem (mul_mem hY ht) (add_mem hρ (mul_mem
        (sub_mem (sub_mem (by simpa using pt_mem (1/2)) (mul_mem (mul_mem (by simpa using pt_mem 2) (add_mem (by simpa using pt_mem 1) ha)) hρ))
        (mul_mem (by simpa only [Rat.cast_div,Rat.cast_ofNat] using pt_mem (17/24)) (mul_mem ha ht))) ht))) (mul_mem (by simpa only [Rat.cast_div,Rat.cast_ofNat] using pt_mem (5/2)) (mul_mem ha ht))
    apply expCap_sound hY0 (by norm_num) hE.1 _ hcap
    have H := ScaledDrift.half_signed q hq hu (huA.trans (by norm_num)) (W:=W) (R:=R) rfl rfl hj'
    rw [heq,hYW,Rat.cast_one,one_mul]
    apply (mul_le_mul_of_nonneg_left H (sq_nonneg a)).trans_eq
    rw [←mul_assoc,hR]
    congr 1
    unfold E C
    rw [hYW];ring_nf
  · let C : ℝ := (curvature b:ℝ)
    have hpos : 0<1-(b.radius.hi:ℝ) := by linarith only [hA]
    have hC0 : 0≤C := by dsimp [C,curvature];push_cast; exact div_nonneg (hp.le.trans ha.2) (by positivity)
    have hCeq : C*(3*(1-(b.radius.hi:ℝ))^2)=b.radius.hi := by
      dsimp [C,curvature];push_cast;field_simp
    have hC : a≤C*(3*(1-a)^2) := by
      nlinarith only [hCeq,ha.2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le (sub_le_sub_left ha.2 1) 2) hC0]
    let E := (L:ℝ)*t^2+Y*t*(1-t)*(ρ-C*t)
    have hE : (logPhase b L T).Contains E := by
      exact add_mem (mul_mem (pt_mem _) (sq_mem ht)) (mul_mem (mul_mem (mul_mem hY ht)
        (sub_mem (by simpa using pt_mem 1) ht)) (sub_mem hρ (mul_mem (pt_mem _) ht)))
    apply expCap_sound hY0 (by push_cast;positivity) hE.1 _ hcap
    have H := direct_majorant_log_interpolation hm q hq hp.le (by linarith only [ha.2,hA]) ht0 ht1 hC hC0 hlog hρe.ge
    dsimp only at H
    rw [show (m:ℝ)*a^2*secondMoment q=Y by rw [hYe];ring] at H
    have Hd := one_div_le_one_div_of_le hpos (sub_le_sub_left ha.2 1)
    push_cast
    apply H.trans
    rw [show -((L:ℝ))*t^2-Y*t*(1-t)*(ρ-C*t) = -E by dsimp only [E];ring]
    calc
      Y/(1-a)*Real.exp (-E) = Y*((1/(1-a))*Real.exp (-E)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Hd (Real.exp_pos _).le) hY0
  · let E := (1/5:ℝ)*(Y*t)*(t-2*ρ)
    have hE : (tailPhase b T).Contains E := by
      dsimp only [tailPhase,E]
      simpa only [mul_assoc] using (mul_mem (by simpa using pt_mem (1/5)) (mul_mem (mul_mem hY ht) (sub_mem ht (mul_mem (by simpa using pt_mem 2) hρ))))
    apply expCap_sound hY0 (by norm_num) hE.1 _ hcap
    have H := compact_half_deleted_decay q hq hu huA hf
    change directMajorant q (a*t) 1≤W*3*Real.exp (-((a*t)^2*W-2*(a*t)*R)/5) at H
    rw [heq,Rat.cast_ofNat,hYW]
    apply (mul_le_mul_of_nonneg_left H (sq_nonneg a)).trans_eq
    dsimp only [E];rw [hYW,hR];ring_nf

theorem integral_le_price {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) (L : ℚ) {ρ Y : ℝ}
    (ha : b.radius.Contains a) (hρ : b.ratio.Contains ρ) (hY : b.mass.Contains Y)
    (hA : (b.radius.hi:ℝ)≤1/2)
    (hYe : Y=a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ)))
    (hρe : (mean (reciprocalFamily a ζ)).re=ρ*a*secondMoment (reciprocalFamily a ζ))
    (hlog : Real.log ‖originProduct (reciprocalFamily a ζ) a 1‖≤-(L:ℝ)) :
    a^2*(∫t in (0:ℝ)..1,t*directMajorant (reciprocalFamily a ζ) a t)≤(price b L:ℝ) := by
  let q := reciprocalFamily a ζ
  let P (j : ℕ) : ℝ := unitNode j
  let U (j : ℕ) : ℝ := (b.mass.hi:ℝ)*(panel b L ⟨unitNode j,unitNode (j+1)⟩:ℝ)
  have hn j : P j=(j:ℝ)/64 := by simp [P,unitNode]
  have h0 (j : ℕ) : 0≤P j := by rw [hn];positivity
  have hstep (j : ℕ) : P j≤P (j+1) := by simp only [hn,Nat.cast_add,Nat.cast_one];linarith
  have h := middle_direct_quadrature (fun t : ℝ=>a^2*directMajorant q a t) (by unfold directMajorant;fun_prop)
    P U (L:=64) (by norm_num [hn]) (by norm_num [hn]) (fun j _=>h0 j) (fun j _=>hstep j) (by
      intro j hj t ht
      have hhi : P (j+1)≤1 := by rw [hn]; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (show j+1≤64 by omega))
      have H := panel_sound hm v ζ hζ b L ⟨unitNode j,unitNode (j+1)⟩ ha hρ hY ht hA
        ((h0 j).trans ht.1) (ht.2.trans hhi) hYe hρe hlog
      have hYpos : 0<Y := by
        have hf := v.floor;rw [←hζ,v.mark_eq] at hf
        have hs : 1/(1+a)^2≤secondMoment q := by
          simpa [q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
            Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using hf
        have hp := v.radius_pos
        rw [hYe];exact mul_pos (sq_pos_of_pos hp) (mul_pos (by exact_mod_cast hm) (lt_of_lt_of_le (by positivity) hs))
      have hpanel := nonneg_of_mul_nonneg_right ((mul_nonneg (sq_nonneg _) (by unfold directMajorant; exact Finset.sum_nonneg fun j _=>mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _=>norm_nonneg _))).trans H) hYpos
      exact H.trans (mul_le_mul_of_nonneg_right hY.2 hpanel))
  have hi : (∫t in (0:ℝ)..1,t*(a^2*directMajorant q a t)) =
      a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) := by
    rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr
    intro t _;ring
  rw [hi] at h
  apply h.trans_eq
  simp only [price,Rat.cast_mul,Rat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [U];simp only [hn];push_cast;ring

end Borcea.InnerRatioGrid
