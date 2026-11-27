import Borcea.EndpointMediumPhysicalRows
import Borcea.EndpointMediumBoundarySound
import Borcea.EndpointMediumPrefix
import Borcea.EndpointMediumReceipts

namespace Borcea.MediumShape
open BorceaVariance MeasureTheory

theorem receipt_sound {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ)) (hρ : (mean (reciprocalFamily a ζ)).re=ρ*a*s)
    (hj : j≤2*(1+a)*ρ) (hj0 : 0≤j) (hmean : ‖mean (reciprocalFamily a ζ)‖^2≤2*ρ*s)
    (ray : Ray (reciprocalFamily a ζ) a ((m:ℝ)*s) ρ j)
    {b : Box} (proof : Receipt b) (hb : b.Contains a s ρ m j) : False := by
  induction proof with
  | void b u hp h =>
    have floors := frame_floors hm v ζ hζ hs hρ hj b hb u (by exact_mod_cast hp)
    rcases of_decide_eq_true h with lo|ang
    · exact ((Rat.cast_lt (K:=ℝ)).mpr lo).not_ge (floors.1.trans hb.second.2)
    · exact ((Rat.cast_lt (K:=ℝ)).mpr ang).not_ge (hb.angle.1.trans floors.2)
  | fork b d t _ _ left right =>
    exact (contains_split hb d t).elim left right
  | leaf b h good =>
    obtain ⟨hbase,numerical⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨ad,boundaryValid⟩ := Bool.and_eq_true_iff.mp hbase
    obtain ⟨hm0,ha0,hp0,hps,htp,htN,hmn,hmup⟩ := of_decide_eq_true ad
    let q := reciprocalFamily a ζ
    let W := (m:ℝ)*s
    let H : ℝ := node h.panels h.top
    let f := b.frame h.trial
    have ss : 0≤s := by rw [hs];exact QuadraticTangZhang.secondMoment_nonneg _
    have mp : 0<(m:ℝ) := by exact_mod_cast hm
    have hp := v.radius_pos
    have Np : (0:ℝ)<h.panels := by exact_mod_cast htp.trans_le htN
    have Hpos : 0<H := by dsimp only [H,node];push_cast;apply sq_pos_of_pos;exact div_pos (by exact_mod_cast htp) Np
    have H1 : H≤1 := by
      dsimp only [H,node];push_cast;exact (pow_le_pow_left₀ (by positivity : 0≤(h.top:ℝ)/h.panels)
        ((div_le_one Np).mpr (by exact_mod_cast htN)) 2).trans (by norm_num)
    have floors := frame_floors hm v ζ hζ hs hρ hj b hb h.trial (by exact_mod_cast hp0)
    have frame := frame_encloses b h.trial hb (by exact_mod_cast ha0) (by exact_mod_cast hm0.le) ss hj0 floors
    have hi := prefix_integral ray f frame h.panels h.top htp htN
    have hf := (panel_encloses ray f frame (node h.panels h.top) (node h.panels h.top) Hpos.le le_rfl le_rfl Hpos H1).1
    have he := boundary_sound hm v ζ hζ hs hρ b h hb (by exact_mod_cast hm0) (by exact_mod_cast ha0)
      (by exact_mod_cast hp0) (by exact_mod_cast hps) Hpos.le H1 boundaryValid
    dsimp only at he
    let B : ℝ := boundary b h
    let Q := ‖(rootPoly z).derivative.eval (z i)‖
    have Qp : 0<Q := norm_pos_iff.mpr v.simple
    have M : (m:ℝ)*‖(rootPoly z).eval ((a-a*H:ℝ):ℂ)‖≤Q*B := by
      rw [show a-a*H=a*(1-H) by ring,mul_comm Q B]
      exact (div_le_iff₀ Qp).mp he
    have B0 : 0≤B := by
      exact (div_nonneg (mul_nonneg mp.le (norm_nonneg _)) Qp.le).trans he
    have f' : originProduct q (a*H) 1=originProduct q a H := by
      simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
    have mh : ‖mean q‖≤(h.mean:ℝ) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hmn)).mp
      apply hmean.trans
      have e := mul_le_mul hb.ratio.2 hb.second.2 ss (by exact_mod_cast hp0)
      have cap : 2*(b.ratio.hi:ℝ)*b.second.hi≤(h.mean:ℝ)^2 := by exact_mod_cast hmup
      nlinarith only [e,cap]
    have h := v.shifted_primitive_determinant hm ζ hζ (mul_nonneg hp.le Hpos.le) M
    change 1≤‖originProduct q (a*H) 1‖+‖mean q‖*B+(a*H)^2*(∫t in (0:ℝ)..1,t*directMajorant q (a*H) t) at h
    rw [f'] at h
    have hnum := (Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true numerical)
    push_cast at hnum
    exact hnum.not_ge (h.trans (add_le_add (add_le_add hf (mul_le_mul_of_nonneg_right mh B0)) hi))

/-- A complete box receipt gives an exclusion over any specified radius,
degree and normalized real-drift window. -/
theorem exclude_window {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hA : a≤9/4) (ar dr mr : FiniteCells.Interval)
    (ha : ar.Contains a) (hd : dr.Contains (m:ℝ))
    (lower : (mr.lo:ℝ)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (upper : (mean (reciprocalFamily a ζ)).re≤(mr.hi:ℝ)*a*secondMoment (reciprocalFamily a ζ))
    (certificate : Receipt ⟨ar,⟨0,1⟩,mr,dr,⟨0,1⟩⟩) : False := by
  obtain ⟨ρ,j,ray,hs,hs1,hj,hj1,cap,hρ,mean⟩ := physical_ray hm v ζ hζ hA
  have coeff := mul_pos v.radius_pos hs
  have hρb : mr.Contains ρ := by
    rw [hρ] at lower upper
    exact ⟨(mul_le_mul_iff_left₀ coeff).mp (by linarith only [lower]),
      (mul_le_mul_iff_left₀ coeff).mp (by linarith only [upper])⟩
  exact receipt_sound hm v ζ hζ rfl hρ cap hj mean ray certificate
    ⟨ha,by simpa [FiniteCells.Interval.Contains] using And.intro hs.le hs1,hρb,hd,
      by simpa [FiniteCells.Interval.Contains] using And.intro hj hj1⟩

end Borcea.MediumShape
