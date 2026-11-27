import Borcea.EndpointSignedAngularDenominator
import Borcea.EndpointSignedModerate

namespace Borcea
open BorceaVariance

/-- Eliminating the angularly weighted third moment couples the angular
fraction directly to the real part of the cubic moment. The parameter
`d` bounds the real drift after the signed trace loss is subtracted. -/
theorem inner_angular_cubic {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W U r K d Δ : ℝ} (ha : 0<a) (ha1 : a≤1) (hw : 0<W)
    (hW : ∑j,‖q j‖^2=W) (hU : ∑j,(q j).im^2=W*U)
    (hr : ∑j,(q j).re=a*W*r) (hK : ∑j,(q j^3).re=W*K)
    (hEnd : ∑j,‖1-(a:ℂ)*q j‖≤(m:ℝ)-Δ) (hd : 0≤d)
    (hslack : a*W*r-Δ/a≤a*W*d) :
    U^2≤d*(2+a^2/2)*U+a*d*(K-a*r-1+(m:ℝ)/W)/2 := by
  let J := ∑j,(q j).im^2
  let V := -(∑j,(q j).re*(q j).im^2)
  have hJ0 : 0≤J := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hJ : J=W*U := hU
  have hU0 : 0≤U := (mul_nonneg_iff_of_pos_left hw).mp (hJ ▸ hJ0)
  have hthird := endpoint_signed_cubic_moment q hq
  rw [hW,hr,hK] at hthird
  rw [show (∑j,(q j).re*(q j).im^2) = -V by simp [V]] at hthird
  have hVW : 4*V≤W*(K-a*r-1+(m:ℝ)/W) := by
    have he : W*(K-a*r-1+(m:ℝ)/W)=W*K-a*W*r-W+(m:ℝ) := by field_simp
    linarith only [he,hthird]
  have hneg : -J≤V := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun j _=>
      mul_le_of_le_one_left (sq_nonneg (q j).im) ((Complex.re_le_norm _).trans (hq j))
    exact neg_le_neg h
  have hpos : V≤J := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun j _=>mul_le_mul_of_nonneg_right
      (show -1≤(q j).re by
        have h := (Complex.re_le_norm (-(q j))).trans (by simpa using hq j)
        simpa only [Complex.neg_re,neg_le] using h) (sq_nonneg (q j).im)
    simp only [neg_one_mul,Finset.sum_neg_distrib] at h
    dsimp only [V,J];linarith
  by_cases hz : J=0
  · have hu : U=0 := (mul_eq_zero.mp (hJ.symm.trans hz)).resolve_left hw.ne'
    have hv : V=0 := by linarith only [hneg,hpos,hz]
    have hk0 : 0≤K-a*r-1+(m:ℝ)/W := (mul_nonneg_iff_of_pos_left hw).mp (by linarith only [hVW,hv])
    rw [hu];nlinarith only [mul_nonneg (mul_nonneg ha.le hd) hk0]
  have hJp := lt_of_le_of_ne hJ0 (Ne.symm hz)
  let T := V/J
  have hT : J*T=V := by dsimp only [T];field_simp
  have hTlo : -1≤T := (le_div_iff₀ hJp).mpr (by linarith only [hneg])
  have hT1 : T≤1 := (div_le_one hJp).mpr hpos
  have hTmul : -(∑j,(q j).re*(q j).im^2)≤J*T := hT.ge
  have hE := endpoint_signed_angular_denominator_of_slack q hq ha hJp (δ:=Δ/a)
    (by rw [mul_div_cancel₀ _ ha.ne'];exact hEnd) rfl hr hTmul
  let B := 1+a*T+Real.sqrt (1+2*a*T+a^2)
  have hat : -a≤a*T := by linarith only [mul_le_mul_of_nonneg_left hTlo ha.le]
  have hZ : 0≤1+2*a*T+a^2 := by nlinarith only [hat,sq_nonneg (1-a)]
  have hB : 0≤B := by dsimp only [B];linarith only [hat,ha1,Real.sqrt_nonneg (1+2*a*T+a^2)]
  have hs : Real.sqrt (1+2*a*T+a^2)≤1+a*T+a^2/2 := by
    have z := Real.sq_sqrt hZ
    nlinarith only [z,sq_nonneg (Real.sqrt (1+2*a*T+a^2)-1)]
  change a*J≤(a*W*r-Δ/a)*B at hE
  have huB := hE.trans (mul_le_mul_of_nonneg_right hslack hB)
  have hB' : B≤2+2*a*T+a^2/2 := by dsimp only [B];linarith only [hs]
  have HH := huB.trans (mul_le_mul_of_nonneg_left hB' (mul_nonneg (mul_nonneg ha.le hw.le) hd))
  have hUupper : U≤d*(2+2*a*T+a^2/2) := by
    apply (mul_le_mul_iff_right₀ (mul_pos ha hw)).mp
    rw [hJ] at HH
    nlinarith only [HH]
  have hT' : 4*(U*T)≤K-a*r-1+(m:ℝ)/W := by
    apply (mul_le_mul_iff_right₀ hw).mp
    rw [←hT,hJ] at hVW
    nlinarith only [hVW]
  nlinarith only [mul_le_mul_of_nonneg_right hUupper hU0,
    mul_le_mul_of_nonneg_left hT' (mul_nonneg ha.le hd)]

end Borcea
