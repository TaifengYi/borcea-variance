import Borcea.EndpointUnitSectorGeometry
import Borcea.EndpointUnitSectorRotation
import Borcea.EndpointUnitSectorCompact
import Borcea.EndpointMiddleAdjointCells

namespace Borcea
open BorceaVariance Set MeasureTheory

/-- The unit half-Gaussian bound in the original coordinates. The archive
parameter `r` gives the angular lower bound on the linear coefficient. -/
theorem markedGaussianAdjoint_unit_of_sector (M Q : ℂ) {W r c : ℝ}
    (hW : 0<W) (hM : 0≤M.re) (hQ : c*W≤Q.re) (hN : ‖Q‖≤W) (hc : 0<c)
    (hr : 0≤r) (hr1 : r≤1) (harg : Real.sqrt (r/2)*‖M‖≤M.re)
    (hsec : (3*(1-r)-4*Real.sqrt (r*(2-r)))/5≤c) :
    1≤(Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q 0‖ := by
  let s := Real.sqrt W
  let L := M/(s:ℂ)
  let C := Q/(W:ℂ)
  have hs : 0<s := Real.sqrt_pos.mpr hW
  have hs2 : (s:ℂ)^2=(W:ℂ) := by exact_mod_cast Real.sq_sqrt hW.le
  have hL : 0≤L.re := by dsimp only [L]; rw [Complex.div_ofReal_re]; exact div_nonneg hM hs.le
  have hC : c≤C.re := by dsimp only [C]; rwa [Complex.div_ofReal_re,le_div_iff₀ hW]
  have hCN : ‖C‖≤1 := by
    dsimp only [C]; rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg hW.le, div_le_one hW]
  have ha : Real.sqrt (r/2)*‖L‖≤L.re := by
    dsimp only [L]; rw [Complex.div_ofReal_re,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le,
      ←mul_div_assoc,div_le_div_iff_of_pos_right hs]; exact harg
  obtain ⟨v,hv,hrv,hnv,hz⟩ :=
    endpoint_unit_sector_geometry L C hL (hc.trans_le hC) hCN hr hr1 ha (hsec.trans hC)
  let w := (s:ℂ)*v
  have hw : w^2=Q := by
    dsimp [w]; rw [mul_pow,hs2,hv]; dsimp [C]; field_simp [Complex.ofReal_ne_zero.mpr hW.ne']
  have hwr : 0<w.re := by
    dsimp [w]; rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; exact mul_pos hs hrv
  have hwp : 0<‖w‖ := norm_pos_iff.mpr (by intro e; rw [e] at hwr; simp at hwr)
  have hws : ‖w‖≤s := by
    dsimp [w]; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnv hs.le
  have hlw : L/v=M/w := by simp only [L,w,div_div]
  rw [hlw] at hz
  have lo := unitGaussianRay_unit_of_compact EndpointWideGaussian.unit_approx_compact (M/w) hz
  have hscl := unitGaussianRay_scale M Q w hM ((mul_pos hc hW).trans_le hQ) hw hwr
  have adj : markedGaussianAdjoint M Q 0=unitGaussianRay (M/w)/w := by
    simpa [markedGaussianAdjoint,markedGaussianPhase,neg_add_rev,sub_eq_add_neg,add_comm] using hscl
  rw [adj,norm_div]
  calc
    1 ≤ (1+‖M/w‖)*‖unitGaussianRay (M/w)‖ := lo
    _ = (‖w‖+‖M‖)*(‖unitGaussianRay (M/w)‖/‖w‖) := by rw [norm_div]; field_simp
    _ ≤ (Real.sqrt W+‖M‖)*(‖unitGaussianRay (M/w)‖/‖w‖) :=
      mul_le_mul_of_nonneg_right (add_le_add_left hws _) (by positivity)

/-- The full archive angular criterion implies unit normalized adjoint mass
for the scaled marked family used by the finite-row test. -/
theorem EndpointViolation.marked_unit_sector {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {r c : ℝ} (hr : 0≤r) (hr1 : r≤1) (ha : r≤a*(mean (reciprocalFamily a ζ)).re)
    (hc : 0<c) (hsec : (3*(1-r)-4*Real.sqrt (r*(2-r)))/5≤c)
    (hJ : let q := reciprocalFamily a ζ
      2*(∑j,(q j).im^2)≤(1-c)*(∑j,‖q j‖^2)) :
    let q := reciprocalFamily a ζ
    let W := a^2*∑j,‖q j‖^2
    let M := ∑j,(a:ℂ)*q j
    let Q := ∑j,((a:ℂ)*q j)^2
    1≤(Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q 0‖ := by
  let q := reciprocalFamily a ζ
  let S := ∑j,q j
  let T := ∑j,q j^2
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hap := v.radius_pos
  obtain ⟨_,hWfloor,hS,_,hT,hnT,hA⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  change (m:ℝ)≤(1+a)^2*W at hWfloor
  change 0≤S.re at hS
  change T.re=W-2*J at hT
  change ‖T‖≤W at hnT
  change a*‖S‖^2≤2*(m:ℝ)*S.re at hA
  change 2*J≤(1-c)*W at hJ
  have hW : 0<W := pos_of_mul_pos_right (hmp.trans_le hWfloor) (sq_nonneg _)
  have meanRe : (mean q).re=S.re/(m:ℝ) := by change _ = (∑j,q j).re/_; rw [Complex.re_sum]; rfl
  change r≤a*(mean q).re at ha
  rw [meanRe,←mul_div_assoc,le_div_iff₀ hmp] at ha
  have hsq : (r/2)*‖S‖^2≤S.re^2 := by
    apply (mul_le_mul_iff_left₀ hmp).mp
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖S‖),mul_le_mul_of_nonneg_left hA hS]
  have hsarg : Real.sqrt (r/2)*‖S‖≤S.re := by
    apply (pow_le_pow_iff_left₀ (by positivity) hS (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,Real.sq_sqrt (show 0≤r/2 by positivity)]
    exact hsq
  have hM : (∑j,(a:ℂ)*q j)=(a:ℂ)*S := by rw [Finset.mul_sum]
  have hQ : (∑j,((a:ℂ)*q j)^2)=((a^2:ℝ):ℂ)*T := by dsimp only [T]; push_cast; simp only [mul_pow,Finset.mul_sum]
  change 1≤(Real.sqrt (a^2*W)+‖∑j,(a:ℂ)*q j‖)*‖markedGaussianAdjoint _ _ 0‖
  rw [hM,hQ]
  apply markedGaussianAdjoint_unit_of_sector _ _ (r:=r) (c:=c) (by positivity)
  · simpa using mul_nonneg hap.le hS
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left (show c*W≤T.re by linarith only [hT,hJ]) (sq_nonneg a)]
  · simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] using
      mul_le_mul_of_nonneg_left hnT (sq_nonneg a)
  · exact hc
  · exact hr
  · exact hr1
  · simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hap.le,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hsarg hap.le]
  · exact hsec

end Borcea
