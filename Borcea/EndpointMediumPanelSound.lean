import Borcea.EndpointMediumPriceData
import Borcea.EndpointMediumPanelPhysics

namespace Borcea.MediumShape
open BorceaVariance

structure Frame.Encloses (b : Frame) (a Y ρ j : ℝ) : Prop where
  radius : a≤b.A
  low : (b.Y:ℝ)≤Y
  high : Y≤b.Z
  mass_nonneg : (0:ℝ)≤b.Y
  drift_low : (b.p:ℝ)≤ρ
  drift_high : ρ≤b.P
  angle_low : (b.j:ℝ)≤j
  angle_high : j≤b.J
  angle_nonneg : 0≤j

private theorem lower_prod {l r t : ℝ} (hl : l≤t) (hr : t≤r) (f : ℝ) :
    min (l*f) (r*f)≤t*f := by
  rcases le_total 0 f with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hr h)

theorem panel_encloses {m : ℕ} {q : Fin m→ℂ} {a W ρ j t : ℝ}
    (h : Ray q a W ρ j) (b : Frame) (hb : b.Encloses a (a^2*W) ρ j)
    (l r : ℚ) (hl : (0:ℝ)≤l) (hlo : (l:ℝ)≤t) (hhi : t≤r) (hr : (0:ℝ)<r) (hr1 : (r:ℝ)≤1) :
    ‖originProduct q a t‖≤(full b l r:ℝ) ∧ directMajorant q a t≤W*(deleted b l r:ℝ) := by
  let A : ℝ := b.A
  let Y := a^2*W
  let k : ℝ := coeffK b r
  let c : ℝ := coeffC b r
  let g : ℝ := coeffG b r
  let U := A*(r:ℝ)
  have ha := h.radius
  have hA : 0≤A := ha.trans hb.radius
  have ht := hl.trans hlo
  have ht1 := hhi.trans hr1
  have hw : 0≤W := h.mass ▸ Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hY : 0≤Y := hb.mass_nonneg.trans hb.low
  have hU : 0≤U := mul_nonneg hA hr.le
  have hu : 0≤a*t := mul_nonneg ha ht
  have huU : a*t≤U := mul_le_mul hb.radius hhi ht hA
  have hU1 : 0<1+U := by linarith only [hU]
  have hK : k=1/(1+U) := by simp [k,coeffK,U,A]
  have hC : c=min k ((1-r)/((r:ℝ)*(1+A))) := by simp [c,k,coeffC,A]
  have hG : g=(1-r)*k/(2*(1+A)) := by simp [g,k,coeffG,A]
  have hk : 0≤k := hK ▸ by positivity
  have hc : 0≤c := hC ▸ le_min hk (div_nonneg (sub_nonneg.mpr hr1) (by positivity))
  have hg : 0≤g := hG ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hr1) hk) (by positivity)
  have hkt : k*(1+a*t)≤1 := by rw [hK,one_div,inv_mul_le_iff₀ hU1];linarith only [huU]
  have hct := (mul_le_mul_of_nonneg_right (show c≤k by rw [hC];exact min_le_left _ _) (by positivity : 0≤1+a*t)).trans hkt
  have hct' : c*t*(1+a)≤1-t := by
    have h₁ := (le_div_iff₀ (show 0<(r:ℝ)*(1+A) by positivity)).mp (show c≤(1-r)/((r:ℝ)*(1+A)) by rw [hC];exact min_le_right _ _)
    have h₂ := mul_le_mul hhi (add_le_add_right hb.radius 1) (by positivity : 0≤1+a) hr.le
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc,hhi]
  have hgt : 2*g*(1+a)*(1+a*t)≤1-t := by
    have hcmp := mul_le_mul (add_le_add_right hb.radius 1) (add_le_add_right huU 1) (by positivity : 0≤1+a*t) (by positivity : 0≤1+A)
    have h₁ : 2*g*(1+A)*(1+U)=1-r := by rw [hG,hK];field_simp <;> ring
    nlinarith only [mul_le_mul_of_nonneg_left hcmp (show 0≤2*g by positivity),h₁,hhi]
  obtain ⟨hshape,hdel,hlinear,hang,hsigned⟩ := ray_bounds h ht ht1 hc hct hct' hg hgt hk hkt
  let F := ‖originProduct q a t‖
  let B (e : ℝ) := F≤Real.exp (-(Y*t*e))
  have down {e e' : ℝ} (he : B e) (hle : e'≤e) : B e' :=
    he.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hle (mul_nonneg hY ht))))
  have join {e e' : ℝ} (x : B e) (y : B e') : B (max e e') := by
    rcases le_total e e' with h|h
    · simpa only [max_eq_right h] using y
    · simpa only [max_eq_left h] using x
  let C := (1+k)*g
  let E := k*((l:ℝ)/2-b.P)
  have hC0 : 0≤C := by dsimp [C];positivity
  have ang : B (E+C*j) := by
    apply down hang
    dsimp only [E,C]
    nlinarith only [mul_le_mul_of_nonneg_left (show (l:ℝ)/2-b.P≤t/2-ρ by linarith only [hlo,hb.drift_high]) hk]
  have common : B (max ((b.p:ℝ)-r/2) (E+C*b.j)) :=
    join (down hlinear (by linarith only [hhi,hb.drift_low]))
      (down ang (add_le_add_right (mul_le_mul_of_nonneg_left hb.angle_low hC0) _))
  have hmom : B (momentPhase b l r:ℝ) := by
    unfold momentPhase
    dsimp only
    split_ifs with hsmall
    · have us : U<1 := by dsimp only [U,A];exact_mod_cast hsmall
      have hu1 := huU.trans_lt us
      have hdiv := div_le_div₀ (sq_nonneg U) (pow_le_pow_left₀ hu huU 2)
        (by linarith only [us] : 0<4*(1-U)) (by linarith only [huU] : 4*(1-U)≤4*(1-a*t))
      let f := 1/2-U/3-U^2/(4*(1-U))
      have hcur : f≤1/2-a*t/3-(a*t)^2/(4*(1-a*t)) := by dsimp [f];linarith only [hdiv,huU]
      let p₀ := (b.p:ℝ)+min ((l:ℝ)*f) ((r:ℝ)*f)
      have hbase : B (p₀-(r:ℝ)*j) := by
        apply down (hsigned hu1)
        dsimp only [p₀]
        nlinarith only [hb.drift_low,lower_prod hlo hhi f,mul_le_mul_of_nonneg_left hcur ht,
          mul_le_mul_of_nonneg_right hhi hb.angle_nonneg]
      have hs' : B ((b.p:ℝ)+min ((l:ℝ)*(f-b.J)) ((r:ℝ)*(f-b.J))) := by
        apply down (hsigned hu1)
        nlinarith only [lower_prod hlo hhi (f-b.J),mul_le_mul_of_nonneg_left hcur ht,
          mul_le_mul_of_nonneg_left hb.angle_high ht,hb.drift_low]
      have hh := join hbase ang
      have mix : B ((C*p₀+(r:ℝ)*E)/(C+r)) := by
        apply down hh
        rw [div_le_iff₀ (by linarith only [hC0,hr])]
        have e₁ := mul_le_mul_of_nonneg_left (le_max_left (p₀-(r:ℝ)*j) (E+C*j)) hC0
        have e₂ := mul_le_mul_of_nonneg_left (le_max_right (p₀-(r:ℝ)*j) (E+C*j)) hr.le
        nlinarith only [e₁,e₂]
      have heq : (curvature (b.A*r):ℝ)=f := by simp [curvature,f,U,A]
      push_cast
      simpa only [scaledLower,Rat.cast_min,Rat.cast_mul,Rat.cast_sub,heq,E,C,p₀,k,g] using join common (join hs' mix)
    · push_cast;exact common
  have hsp : (shapePhase b l r:ℝ)≤c*t^2*Y/2 := by
    unfold shapePhase;push_cast
    have e := mul_le_mul (pow_le_pow_left₀ hl hlo 2) hb.low hb.mass_nonneg (sq_nonneg t)
    nlinarith only [mul_le_mul_of_nonneg_left e hc]
  have hs0 : (0:ℝ)≤shapePhase b l r := by unfold shapePhase;push_cast;change 0≤c*(l:ℝ)^2*↑b.Y/2;positivity [hb.mass_nonneg]
  have hfull : F≤Real.exp (-(phase b l r:ℝ)) := by
    unfold phase;push_cast
    have hx := hshape.trans (Real.exp_le_exp.mpr (neg_le_neg hsp))
    have hm' : F≤Real.exp (-(↑b.Y*(l:ℝ)*max 0 (momentPhase b l r:ℝ))) := by
      by_cases hm : (0:ℝ)≤momentPhase b l r
      · rw [max_eq_right hm]
        apply hmom.trans (Real.exp_le_exp.mpr _)
        exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul hb.low hlo hl hY) hm)
      · rw [max_eq_left (le_of_not_ge hm),mul_zero,neg_zero]
        exact hshape.trans (Real.exp_le_exp.mpr (by change -(c*t^2*Y/2)≤0;exact neg_nonpos.mpr (by positivity)))
    rcases le_total (shapePhase b l r:ℝ) (↑b.Y*(l:ℝ)*max 0 (momentPhase b l r:ℝ)) with hh|hh
    · rw [max_eq_right hh];exact hm'
    · rw [max_eq_left hh];exact hx
  have hp0 : (0:ℝ)≤phase b l r := by unfold phase;push_cast;exact hs0.trans (le_max_left _ _)
  have hfull' : F≤(full b l r:ℝ) := hfull.trans (by
    unfold full
    simpa only [Rat.cast_neg] using FockArithmetic.expUp_sound (-(phase b l r)) (by exact_mod_cast (by linarith only [hp0] : -((phase b l r):ℝ)<1024)))
  refine ⟨hfull',?_⟩
  have he := FockArithmetic.expUp_sound (-(shapePhase b l r)) (by exact_mod_cast (by linarith only [hs0] : -((shapePhase b l r):ℝ)<1024))
  rw [Rat.cast_neg] at he
  have base := hdel.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hsp)).trans he)
    (by norm_num : (0:ℝ)≤3)) hw)
  unfold deleted;split_ifs with small
  · have us : U<1 := by dsimp only [U,A];exact_mod_cast small
    have ff : ‖∏i,(1-((a*t:ℝ):ℂ)*q i)‖≤(full b l r:ℝ) := by simpa only [F,originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul] using hfull'
    have d := middle_deleted_price_of_full q h.unit hu (huU.trans_lt us) rfl h.mass ff
    push_cast;rw [mul_min_of_nonneg _ _ hw]
    refine le_min base (d.trans (mul_le_mul_of_nonneg_left ?_ hw))
    exact div_le_div_of_nonneg_left ((norm_nonneg _).trans ff) (sub_pos.mpr us) (sub_le_sub_left huU _)
  · push_cast;exact base

end Borcea.MediumShape
