import Borcea.EndpointFiniteGaussianWindow
import Borcea.EndpointModerateFifteenImaginary
import Borcea.EndpointBridgeFockTerminal
import Borcea.EndpointBridgeFockBoxes300

namespace Borcea.CompactFock.SignedPrefix
open BorceaVariance MeasureTheory Set FiniteCells

theorem product_bound {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha0 : 1/10≤a) (ha1 : a≤3/25) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    let q := reciprocalFamily a ζ
    let X := (m:ℝ)*a^2
    let ρ := (mean q).re/a
    let I := (∑j,(q j).im^2)/(m:ℝ)
    ‖originProduct q a t‖≤Real.exp (-(X*(ρ*t+(492/1000-I)*t^2-t^3/22))) := by
  let q := reciprocalFamily a ζ
  let S : Multiset ℂ := List.ofFn q
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let M := ∑j,q j
  let Q := ∑j,q j^2
  let u := a*t
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hu : 0≤u := mul_nonneg hp.le ht0
  have huA := (mul_le_of_le_one_right hp.le ht1).trans ha1
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have hs (x : ℂ) (hx : x∈S) : ‖x‖≤1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
    exact hq j
  have H := (finite_gaussian_product_bound S hs hu (by change a*t<1;linarith only [huA])).2
  simp only [S,Multiset.map_coe,Multiset.sum_coe,Multiset.prod_coe,List.map_ofFn,List.sum_ofFn,
    List.prod_ofFn,Function.comp_def] at H
  obtain ⟨hw,_,_,_,hQ,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hw
  change Q.re=W-2*J at hQ
  have hs0 := (v.compact_inner_mass_floor hm ha0 (by linarith) ζ hζ).1
  have hW : 984/1000*(m:ℝ)≤W := by
    rw [show W=(m:ℝ)*secondMoment q from sum_sq_eq_card_mul_secondMoment hm0 q]
    apply le_of_le_of_eq (mul_le_mul_of_nonneg_right (show (984/1000:ℝ)≤secondMoment q by
      linarith only [hs0,pow_le_pow_left₀ hp.le ha1 2]) hmR.le)
    ring
  have hrem : W*u^3/(3*(1-u))≤(m:ℝ)*a^2*t^3/22 := by
    have hden : 0<3*(1-u) := by dsimp only [u];linarith only [huA]
    rw [div_le_iff₀ hden]
    have huA' : u≤3/25 := huA
    have ha' : 22*a≤3*(1-u) := by linarith only [ha1,huA']
    have h1 := mul_le_mul_of_nonneg_right hw (pow_nonneg hu 3)
    have h2 := mul_le_mul_of_nonneg_right ha' (by positivity : 0≤(m:ℝ)*a^2*t^3)
    dsimp only [u] at h1 h2 ⊢
    nlinarith only [h1,h2]
  have hmreu : (m:ℝ)*(mean q).re=M.re := by change (m:ℝ)*((∑j,(q j).re)/(m:ℝ))=M.re; rw [Complex.re_sum]; field_simp
  change ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-M.re*u-Q.re*u^2/2+W*u^3/(3*(1-u))) at H
  dsimp only
  change ‖originProduct q a t‖≤_
  rw [show originProduct q a t=∏j,(1-(u:ℂ)*q j) by simp [u,originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]]
  apply H.trans (Real.exp_le_exp.mpr _)
  rw [hQ,←hmreu]
  have hW' := mul_le_mul_of_nonneg_right hW (sq_nonneg u)
  dsimp only [u] at hW' hrem ⊢
  change _≤-((m:ℝ)*a^2*((mean q).re/a*t+(492/1000-J/(m:ℝ))*t^2-t^3/22))
  have hre : (m:ℝ)*a^2*((mean q).re/a*t+(492/1000-J/(m:ℝ))*t^2-t^3/22)=
      (m:ℝ)*a*(mean q).re*t+(492/1000*(m:ℝ)-J)*(a*t)^2-(m:ℝ)*a^2*t^3/22 := by
    field_simp
  rw [hre]
  nlinarith only [hW',hrem]

theorem prefix_lower {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (H : ℝ) : 1≤signedTerm z a (mean (reciprocalFamily a ζ)) H+
    ∫t in (0:ℝ)..H,t*(a^2*directMajorant (reciprocalFamily a ζ) a t) := by
  let q := reciprocalFamily a ζ
  have hp := v.shifted_primitive_signed hm ζ hζ (a*H)
  dsimp only at hp
  rw [show a-a*H=a*(1-H) by ring] at hp
  have hD (t : ℝ) : directMajorant q (a*H) t=directMajorant q a (H*t) := by
    simp only [directMajorant,Complex.ofReal_mul,mul_assoc]
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun t:ℝ=>t*directMajorant q a t) H
  simp only [smul_eq_mul,mul_one,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at hs
  change 1≤signedTerm z a (mean q) H+(a*H)^2*(∫ t in (0:ℝ)..1,t*directMajorant q (a*H) t) at hp
  apply hp.trans_eq
  congr 1
  change _=∫t in (0:ℝ)..H,t*(a^2*directMajorant q a t)
  simp_rw [show ∀ t:ℝ,t*(a^2*directMajorant q a t)=a^2*(t*directMajorant q a t) by intro t;ring]
  rw [intervalIntegral.integral_const_mul,←hs]
  simp only [hD]
  ring

end Borcea.CompactFock.SignedPrefix
