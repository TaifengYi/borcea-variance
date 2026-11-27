import Borcea.EndpointExteriorVariationDisk
import Borcea.EndpointExteriorCollisionPhysical
import Borcea.EndpointExteriorArchivedLinear

namespace Borcea.ExteriorVariationDisk

/-- The absolute collision test needs a reserve of five mean small-factor
sizes once the full complex symbol is in the right half-plane. -/
theorem reserve_impossible {H p : ℕ} (hH : 5000≤H) (hp : p≤349)
    {b : Fin H → ℂ} {u : ℂ} {a : ℝ} (ha : 0<a) (hu : ‖u‖≤a)
    (hhalf : ‖u‖≤((H:ℝ)+2)/2)
    (hkeep : (p:ℝ)*a+5*(1017/1000)*((H:ℝ)+2)*((∑ j,‖b j‖)/(H:ℝ)) < ((H:ℝ)+2)*(1017/1000))
    (habs : ‖∑ l∈Finset.range (H+1),betaSymmetric b l/(H.choose l:ℂ)*endpointBetaRow H p l u‖ ≤ 1/1000) : False := by
  let x := (∑ j,‖b j‖)/(H:ℝ)
  let B := (H:ℝ)+2
  let R : ℝ := 1017/1000
  have hR : 0<R := by norm_num [R]
  have hB : 0<B := by dsimp [B]; positivity
  have hx : 0≤x := by dsimp [x]; positivity
  have hp0 := Nat.cast_nonneg (α:=ℝ) p
  change (p:ℝ)*a+5*R*B*x<B*R at hkeep
  have hx5 : x≤1/5 := by
    have h : 5*x*(B*R)<1*(B*R) := by
      rw [one_mul,show 5*x*(B*R)=5*R*B*x by ring]
      exact (le_add_of_nonneg_left (mul_nonneg hp0 ha.le)).trans_lt hkeep
    linarith only [(mul_lt_mul_iff_left₀ (mul_pos hB hR)).mp h]
  by_cases hp2 : 2≤p
  swap
  · have hr : (p:ℝ)*‖u‖/B≤1/2 := (div_le_iff₀ hB).mpr (by
      have hh : (p:ℝ)≤1 := by exact_mod_cast (show p≤1 by omega)
      dsimp only [B] at *; nlinarith only [hhalf,mul_le_mul_of_nonneg_right hh (norm_nonneg u)])
    have hh := (endpointBeta_archived_linear (by omega) b u hx5 (by norm_num) hr).trans habs
    norm_num at hh
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  let A := (diskMultiplier p:ℝ)/1000
  have hnat : 100≤200-100/(p.sqrt+1) := by have := Nat.div_le_self 100 (p.sqrt+1); omega
  have hAl : (500:ℝ)≤diskMultiplier p := by exact_mod_cast (show 500≤diskMultiplier p by dsimp [diskMultiplier]; omega)
  have hA : 0<A := by dsimp only [A]; linarith only [hAl]
  have hA1 : A≤1 := (div_le_one (by norm_num)).mpr (by
    exact_mod_cast (show diskMultiplier p≤1000 from Nat.mul_le_mul_left 5 (Nat.sub_le 200 _)))
  let C := R/A
  have hC : 0<C := div_pos hR hA
  have hRC : R≤C := (le_div_iff₀ hA).mpr (mul_le_of_le_one_right hR.le hA1)
  let S := (p:ℝ)*a/B
  let U := 1-S/R
  have hS : 0<S := div_pos (mul_pos pp ha) hB
  have h5x : 5*x<U := by
    dsimp only [U,S]
    rw [div_div]
    have hh : (p:ℝ)*a/(B*R)<1-5*x := (div_lt_iff₀ (mul_pos hB hR)).mpr (by nlinarith only [hkeep])
    linarith only [hh]
  have hU : 0<U := by linarith
  have hU1 : U<1 := by dsimp [U]; linarith only [div_pos hS hR]
  have hSU : S=R*(1-U) := by dsimp only [U]; field_simp; ring
  have hSC : S≤C*(1-U) := hSU ▸ mul_le_mul_of_nonneg_right hRC (by linarith)
  have hpN : (p:ℂ)≠0 := by exact_mod_cast pp.ne'
  have hBN : ((H:ℂ)+2)≠0 := by exact_mod_cast (show (H:ℝ)+2≠0 by positivity)
  have hpos (w : ℂ) (hw : ‖w‖≤R) :
      C/50 ≤ (((C:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re := by
    let u' := -((H:ℂ)+2)*w/(p:ℂ)
    have hphys : ‖u'‖≤B/(p:ℝ)*R := by
      dsimp only [u']; rw [norm_div,norm_mul,norm_neg,Complex.norm_natCast,
        show ‖(H:ℂ)+2‖=B by simpa [B] using Complex.norm_natCast (H+2)]
      apply (div_le_iff₀ pp).mpr
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ pp.ne']
      exact mul_le_mul_of_nonneg_left hw hB.le
    have h := symbol_norm hH hp2 hp u' hphys
    let F := endpointBetaRow H p 0 u'
    have he : -u'/((B/(p:ℝ)*R:ℝ):ℂ)=w/(R:ℂ) := by
      dsimp only [u',B]; push_cast
      field_simp [hpN,hBN,Complex.ofReal_ne_zero.mpr hR.ne']
    change ‖(1-(A:ℂ)*(-u'/((B/(p:ℝ)*R:ℝ):ℂ)))*F-1‖≤98/100 at h
    rw [he] at h
    have hs := (abs_le.mp (Complex.abs_re_le_norm ((1-(A:ℂ)*(w/(R:ℂ)))*F-1))).1
    simp only [Complex.sub_re,Complex.one_re] at hs
    have heq : ((C:ℂ)-w)*F = (C:ℂ)*((1-(A:ℂ)*(w/(R:ℂ)))*F) := by
      dsimp only [C]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hA.ne',Complex.ofReal_ne_zero.mpr hR.ne']
    change C/50≤(((C:ℂ)-w)*F).re
    rw [heq,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1/50≤((1-(A:ℂ)*(w/(R:ℂ)))*F).re by linarith only [h,hs]) hC.le]
  let bound := ∑ j,‖b j‖
  have hb : 0≤bound := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hbj (j : Fin H) : ‖b j‖≤bound := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hcol := endpointBeta_archived_collision (by omega : 0<H) (by omega : 0<p) b u hb hbj hR hC
    (div_pos hC (by norm_num) : 0<C/50) hU hU1 hU
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp0) hB.le) hSU.le hSC hpos
    (by change x<U; linarith only [hx,h5x]) (by change x<U; linarith only [hx,h5x])
  let F := ‖endpointBetaRow H p 0 u‖
  have hF : 1/100≤F := by
    have hscaled : (1/100:ℝ)*(C+R)≤C/50 := by
      calc
        _ ≤ (1/100:ℝ)*(C+C) := mul_le_mul_of_nonneg_left (add_le_add_right hRC C) (by norm_num)
        _ = C/50 := by ring
    exact ((le_div_iff₀ (add_pos hC hR)).mpr hscaled).trans hcol.1
  let e := x/U
  have he : 0≤e := div_nonneg hx hU.le
  have he5 : e≤1/5 := (div_le_iff₀ hU).mpr (by linarith only [h5x])
  have hG : (1+e)/((1-e)*(1-e)) ≤ 15/8 := by
    have hh : 0<1-e := by linarith
    rw [div_le_iff₀ (mul_pos hh hh)]
    nlinarith only [mul_le_mul (show (4:ℝ)/5≤1-e by linarith) (show (4:ℝ)/5≤1-e by linarith)
      (by norm_num : (0:ℝ)≤4/5) hh.le,he5]
  have hh := hcol.2.1.trans habs
  change F*(2-(1+e)/((1-e)*(1-e)))≤1/1000 at hh
  nlinarith only [hh,mul_le_mul hF (show 1/8≤2-(1+e)/((1-e)*(1-e)) by linarith only [hG])
    (by norm_num : (0:ℝ)≤1/8) (norm_nonneg (endpointBetaRow H p 0 u))]

end Borcea.ExteriorVariationDisk
