import Borcea.EndpointMiddleShapeEnvelope

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory Set

def gridPoint (G j : ℕ) : ℚ := 2*j/G

def radiusCap (B wl wh : ℚ) : ℚ :=
  let δ := max 0 (max (1-wh) (wl-1))
  if δ>0 then min (B^2) (1/δ^2) else B^2

def factorCap (B l h wl wh : ℚ) : ℚ :=
  let D := radiusCap B wl wh
  min ((1+h*B)^2) (max ((1-l/(1+wh))^2)
    (max (1-l+l*(wh^2-1+l)*D) (1-h+h*(wh^2-1+h)*D)))

/-- Rational supporting plane for one marked-distance and time cell. -/
def Accepted (G : ℕ) (B l h b β : ℚ) : Prop :=
  -16≤b ∧ 0≤β ∧ (1+h)^2≤(1+(b+2*β)/16)^32 ∧
    ∀j : Fin G, factorCap B l h (gridPoint G j) (gridPoint G (j+1:ℕ)) ≤
      (1+(b+β*gridPoint G j)/16)^32

instance (G : ℕ) (B l h b β : ℚ) : Decidable (Accepted G B l h b β) := by unfold Accepted; infer_instance

private theorem size_cap (A : ℂ) {w : ℝ} {B wl wh : ℚ} (hA : ‖A‖≤B)
    (hw : ‖1-A‖=w*‖A‖) (hl : (wl:ℝ)≤w) (hh : w≤wh) : ‖A‖^2≤(radiusCap B wl wh:ℝ) := by
  let δ := max 0 (max (1-wh) (wl-1))
  have hB := pow_le_pow_left₀ (norm_nonneg A) hA 2
  change _≤((if δ>0 then min (B^2) (1/δ^2) else B^2 : ℚ):ℝ)
  split_ifs with hd
  · push_cast
    apply le_min hB
    have hd' : 0<(δ:ℝ) := Rat.cast_pos.mpr hd
    have hδ : (δ:ℝ)≤|1-w| := by
      dsimp only [δ]; push_cast
      apply max_le (abs_nonneg _)
      apply max_le
      · exact (sub_le_sub_left hh 1).trans (le_abs_self _)
      · nlinarith only [hl,neg_le_abs (1-w)]
    have hsize := (mul_le_mul_of_nonneg_right hδ (norm_nonneg A)).trans (middle_shape_factor_radii A hw).2
    rw [le_div_iff₀ (sq_pos_of_pos hd')]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hd'.le (norm_nonneg A)) hsize 2]
  · simpa only [Rat.cast_pow] using hB

private theorem factor_cap (A : ℂ) {w t : ℝ} {B l h wl wh : ℚ} (hA : ‖A‖≤B)
    (hw : 0≤w) (hr : ‖1-A‖=w*‖A‖) (hwlo : (wl:ℝ)≤w) (hwhi : w≤wh)
    (hl : (0:ℝ)≤l) (hlt : (l:ℝ)≤t) (hth : t≤h) (hh : (h:ℝ)≤1) : ‖1-(t:ℂ)*A‖^2≤(factorCap B l h wl wh:ℝ) := by
  dsimp only [factorCap]; push_cast
  apply le_min
  · have ht := hl.trans hlt
    have hn := norm_sub_le (1:ℂ) ((t:ℂ)*A)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht] at hn
    exact pow_le_pow_left₀ (norm_nonneg _) (hn.trans (by linarith only [mul_le_mul hth hA (norm_nonneg _) (ht.trans hth)])) 2
  · exact middle_shape_factor_cell A hw hwhi hr hl hlt hth hh (size_cap A hA hr hwlo hwhi)

private theorem exp_support {A x y : ℝ} (hA : 0≤A) (hx : -16≤x) (hxy : x≤y)
    (hp : A^2≤(1+x/16)^32) : A≤Real.exp y := by
  have h0 : 0≤1+x/16 := by linarith only [hx]
  have h1 : A≤(1+x/16)^16 := (sq_le_sq₀ hA (pow_nonneg h0 _)).mp (by simpa only [←pow_mul] using hp)
  have h2 := pow_le_pow_left₀ h0 (by linarith only [Real.add_one_le_exp (x/16)] : 1+x/16≤Real.exp (x/16)) 16
  rw [←Real.exp_nat_mul] at h2
  apply (h1.trans h2).trans (Real.exp_le_exp.mpr _)
  norm_num; linarith only [hxy]

/-- Rational verification of a finite first-moment support plane implies
its bound for every complex single factor on the whole time cell. -/
theorem accepted_factor {G : ℕ} (hG : 0<G) {B l h b β : ℚ}
    (ok : Accepted G B l h b β) (A : ℂ) {w t : ℝ} (hA : ‖A‖≤B)
    (hw : 0≤w) (hr : ‖1-A‖=w*‖A‖) (hl : (0:ℝ)≤l) (hlt : (l:ℝ)≤t) (hth : t≤h)
    (hh : (h:ℝ)≤1) : ‖1-(t:ℂ)*A‖≤Real.exp ((b:ℝ)+(β:ℝ)*w) := by
  obtain ⟨hb,hβ,htail,hcells⟩ := ok
  have hb' : -(16:ℝ)≤b := by exact_mod_cast hb
  have hβ' : (0:ℝ)≤β := Rat.cast_nonneg.mpr hβ
  by_cases hw2 : 2≤w
  · apply exp_support (norm_nonneg _) (x:=(b:ℝ)+2*(β:ℝ))
    · linarith only [hb',hβ']
    · nlinarith only [mul_le_mul_of_nonneg_left hw2 hβ']
    · have h := pow_le_pow_left₀ (norm_nonneg _) (middle_shape_factor_tail A hw2 hr (hl.trans hlt) hth) 2
      apply h.trans; exact_mod_cast htail
  let j := ⌊(G:ℝ)*w/2⌋₊
  have hg : 0<(G:ℝ) := by exact_mod_cast hG
  have hhj : (j:ℝ)≤(G:ℝ)*w/2 := Nat.floor_le (by positivity)
  have hlj : (G:ℝ)*w/2<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have jG : j<G := by exact_mod_cast (show (j:ℝ)<G by nlinarith only [hhj,mul_pos hg (sub_pos.mpr (lt_of_not_ge hw2))])
  have grid (k : ℕ) : (gridPoint G k:ℝ)=2*(k:ℝ)/(G:ℝ) := by dsimp [gridPoint]; push_cast; rfl
  have hj0 : (0:ℝ)≤gridPoint G j := by rw [grid]; positivity
  have hj1 : (gridPoint G j:ℝ)≤w := by rw [grid,div_le_iff₀ hg]; nlinarith only [hhj]
  have hj2 : w≤(gridPoint G (j+1):ℝ) := by rw [grid,le_div_iff₀ hg]; push_cast; nlinarith only [hlj.le]
  apply exp_support (norm_nonneg _) (x:=(b:ℝ)+(β:ℝ)*(gridPoint G j:ℝ))
    (by linarith only [hb',mul_nonneg hβ' hj0]) (by linarith only [mul_le_mul_of_nonneg_left hj1 hβ'])
  apply (factor_cap A hA hw hr hj1 hj2 hl hlt hth hh).trans
  have hj := hcells ⟨j,jG⟩
  push_cast at hj ⊢
  exact_mod_cast hj

/-- A checked supporting plane bounds both products of an actual endpoint
violation, uniformly throughout its closed time cell. -/
theorem physical_plane {m G : ℕ} (hm : 0<m) (hG : 0<G)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {B l h b β : ℚ} (ok : Accepted G B l h b β) (ha : a≤B) (hl : (0:ℝ)≤l)
    {t : ℝ} (hlt : (l:ℝ)≤t) (hth : t≤h) (hh : (h:ℝ)≤1) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a t‖≤Real.exp ((m:ℝ)*((b:ℝ)+(β:ℝ)/a)) ∧
    directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp (((m:ℝ)-1)*((b:ℝ)+(β:ℝ)/a)+(β:ℝ)/a) := by
  intro q
  let w j := ‖ζ j‖/a
  let A j := (a:ℂ)*q j
  obtain ⟨hs,hj⟩ := v.middle_shape_coordinates hm ζ hζ
  apply middle_shape_affine_products q w v.radius_pos (Rat.cast_nonneg.mpr ok.2.1) (fun j => (hj j).1) hs
  intro j
  have h := accepted_factor hG ok (A j) ((hj j).2.2.trans ha) (hj j).1 (hj j).2.1 hl hlt hth hh
  simpa only [A,mul_left_comm,mul_assoc] using h

end Borcea.EndpointShape
