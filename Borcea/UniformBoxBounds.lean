import Borcea.UniformScatter
import Borcea.CentroidPanelGeometry
import Borcea.CentroidSource14
import Borcea.LowDegreeEnergy
import Borcea.LowDegreeJensen
import Borcea.LowDegreeCoefficientBounds

namespace Borcea.LowDegreeCover.UniformBoxes
open BorceaVariance FiniteExclusions FiniteCells

/-- A radial scatter bound and the modulus of the mean give a signed
lower bound, by expanding the distance to the real number a*s. -/
def scatterFloor (b : Box) (V D : ℚ) : ℚ :=
  let u := b.rl^2+(b.al*b.sl)^2-V*D
  if 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0<b.ah*b.sh ∧ 0<u then u/(2*b.ah*b.sh) else -1

theorem scatterFloor_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Box)
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q))
    {V D : ℚ} (v0 : 0<V) (hV : secondMoment w.critical≤(V:ℝ))
    (hD : ReciprocalLoss.scatter w.q≤(m:ℝ)*(D:ℝ)) :
    (scatterFloor b V D:ℝ)≤(mean w.q).re := by
  let s := secondMoment w.q
  let r := mean w.q
  have sq := w.scatter_distance hm (by exact_mod_cast v0) hV hD
  have s0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg _
  have norm1 := QuadraticTangZhang.norm_meanComplex_le_one hm w.q
    ((secondMoment_reciprocal_lt_one hm w.a w.critical w.far).le)
  have trivial := Complex.abs_re_le_norm r
  dsimp only [scatterFloor]
  split_ifs with ok
  · obtain ⟨al,rl,sl,pos,num⟩ := ok
    let z := (b.rl:ℝ)^2+((b.al:ℝ)*(b.sl:ℝ))^2-(V:ℝ)*(D:ℝ)
    have zz : 0<z := by dsimp only [z]; exact_mod_cast num
    have pp : 0<(b.ah:ℝ)*(b.sh:ℝ) := by exact_mod_cast pos
    have a0 : 0≤(b.al:ℝ) := by exact_mod_cast al
    have ls0 : 0≤(b.sl:ℝ) := by exact_mod_cast sl
    have lr0 : 0≤(b.rl:ℝ) := by exact_mod_cast rl
    have lower := mul_le_mul hb.1 hb.2.2.2.2.1 ls0 w.nonneg
    have upper := mul_le_mul hb.2.1 hb.2.2.2.2.2 s0 (w.nonneg.trans hb.2.1)
    have sa := pow_le_pow_left₀ (mul_nonneg a0 ls0) lower 2
    have sr := pow_le_pow_left₀ lr0 hb.2.2.1 2
    rw [norm_sub_real_sq] at sq
    change ‖r‖^2-2*(w.a*s)*r.re+(w.a*s)^2 ≤ (V:ℝ)*(D:ℝ) at sq
    have side : z ≤ 2*(w.a*s)*r.re := by dsimp only [z]; linarith only [sq,sa,sr]
    have rp : 0≤r.re := by
      by_contra! bad
      have p := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ)≤2)
        (mul_nonneg w.nonneg s0)) bad.le
      linarith only [side,zz,p]
    push_cast
    change z/(2*(b.ah:ℝ)*(b.sh:ℝ))≤r.re
    apply (div_le_iff₀ (by linarith only [pp] : 0<2*(b.ah:ℝ)*(b.sh:ℝ))).mpr
    have h := mul_le_mul_of_nonneg_right upper rp
    linarith only [side,h]
  · push_cast
    change -1≤r.re
    linarith only [neg_abs_le r.re,trivial,norm1]

def scatterCap (b : Box) (logS J : ℚ) : ℚ := 2*b.sh*max 0 (logS+2*J)

def realCap (b : Box) (V J D F : ℚ) : ℚ :=
  max F (max (Panel.geometricFloor V b) (max (realFloor b V J) (scatterFloor b V D)))

def meanPower (b : Box) (D : ℚ) : ℚ := 5/8*b.sh+3/8*(b.sh^2+D)

def primaryCap (m : ℕ) : ℚ := 1-(22/49)*(9/25)/m

def factorOK (m : ℕ) (b : Box) (V H D K : ℚ) : Bool := decide
    (0≤K ∧ (1-H≤K^2 ∨ V*b.sh≤K^2 ∨
      primaryCap m^7*b.sh^4≤K^11 ∨ primaryCap m^7*meanPower b D^4≤K^11))

theorem factorOK_sound {m : ℕ} (hm : 0<m) (h39 : m≤39) (w : Configuration m) (b : Box)
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (hz : ∑j,w.z j=0)
    (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (hU : 1≤(∑j,‖w.z j‖^2)/((m:ℝ)+1))
    {V H D K : ℚ} (hV : secondMoment w.critical ≤ (V:ℝ))
    (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q)
    (hD : ReciprocalLoss.scatter w.q≤(m:ℝ)*(D:ℝ))
    (ok : factorOK m b V H D K=true) : factorMean w.q w.a 1≤(K:ℝ) := by
  obtain ⟨K0,h|h|h|h⟩ := of_decide_eq_true ok
  · have eq := factorMean_sq_le_beta hm w.q w.a 1
    simp only [beta,one_pow,mul_one] at eq
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by exact_mod_cast K0)
      (by linarith only [eq,hH,show 1-(H:ℝ)≤(K:ℝ)^2 by exact_mod_cast h])
  · have nonzero (j) := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
    have hv := factorMean_endpoint_sq_le hm w.a w.critical nonzero hV
    change (factorMean w.q w.a 1)^2 ≤ (V:ℝ)*secondMoment w.q at hv
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by exact_mod_cast K0) ((hv.trans
      (mul_le_mul_of_nonneg_left hb.2.2.2.2.2 ((QuadraticTangZhang.secondMoment_nonneg _).trans hV))).trans
      (by exact_mod_cast h))
  · have hT : criticalBudget1710 false m ((∑j,‖w.z j‖^2)/((m:ℝ)+1)) ≤ (primaryCap m:ℝ) := by
      simpa [primaryCap] using uniform_primary_budget hm h39 hU
    have tp : (0:ℝ)≤(primaryCap m:ℝ) := by
      have p : (1:ℝ)≤m := by exact_mod_cast hm
      unfold primaryCap; push_cast; apply sub_nonneg.mpr
      apply (div_le_iff₀ (by linarith : (0:ℝ)<m)).mpr
      linarith
    have phy := w.factor_pow_eleven hm hz c hc hT
    have term := pow_le_pow_left₀ (QuadraticTangZhang.secondMoment_nonneg w.q) hb.2.2.2.2.2 4
    exact le_of_pow_le_pow_left₀ (by decide : (11:ℕ)≠0) (by exact_mod_cast K0) ((phy.trans
      (mul_le_mul_of_nonneg_left term (pow_nonneg tp 7))).trans (by exact_mod_cast h))
  · have ht := seventeenTenths_criticalSharp (by omega : 2≤m+1) w.z c hz hc
    rw [←w.enumeration] at ht
    simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at ht
    change (∑j,‖w.critical j‖^(11/7:ℝ))/(m:ℝ) ≤ criticalBudget1710 false m ((∑j,‖w.z j‖^2)/((m:ℝ)+1)) at ht
    have hT : (∑j,‖w.critical j‖^(11/7:ℝ))/(m:ℝ) ≤ (primaryCap m:ℝ) :=
      ht.trans (by simpa [primaryCap] using uniform_primary_budget hm h39 hU)
    have phy := w.holder_scatter hm hb.2.2.2.2.2 hD hT
    exact le_of_pow_le_pow_left₀ (by decide : (11:ℕ)≠0) (by exact_mod_cast K0)
      (phy.trans (by simpa [meanPower] using (Rat.cast_le (K:=ℝ)).mpr h))

end Borcea.LowDegreeCover.UniformBoxes

