import Borcea.EndpointCompactDirectCells
import Borcea.EndpointBridgeRadialCauchy
import Borcea.EndpointRadialGaussianSharp

namespace Borcea.MediumShape
open BorceaVariance

private theorem sqrt_exp {s : ℝ} (hs : 0≤s) (x : ℝ) :
    x*Real.sqrt s≤Real.exp ((x^2*s-1)/2) := by
  have h := Real.add_one_le_exp ((x^2*s-1)/2)
  nlinarith only [h,sq_nonneg (x*Real.sqrt s-1),
    congrArg (fun u : ℝ=>x^2*u) (Real.sq_sqrt hs)]

/-- Three bounds for the shifted primitive. The third splits the
critical-distance determinant at an arbitrary positive threshold. -/
theorem shift_prices {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {x : ℝ} (hx : 0≤x) :
    let s := secondMoment (reciprocalFamily a ζ)
    let n := (m:ℝ)+1
    let b := (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/‖(rootPoly z).derivative.eval (z i)‖
    b ≤ (1+x)*Real.exp ((m:ℝ)*((1+x)^2*s-1)/2) ∧
    (x≤6/25 → b≤Real.exp (n*x^2/2+(m:ℝ)*(s-1)/2)) ∧
    (∀ G w : ℝ, 0<G → 0≤w → G≤(m:ℝ)*(a-(mean (reciprocalFamily a ζ)).re-w) →
      x≤1/10 → b≤max (Real.exp (n*x^2/2)/G)
        (Real.exp (n*(13/25*x^2-w^2/8)+(m:ℝ)*(s-1)/2))) := by
  intro s n b
  let P := rootPoly z
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/n
  let Q := ‖P.derivative.eval (z i)‖
  have hQ : 0<Q := norm_pos_iff.mpr v.simple
  have hn : 0<n := by dsimp [n];positivity
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg _
  have hD : 1≤D := by
    apply Finset.one_le_prod
    intro j _
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hQD : Q=n*D := by
    have h := norm_derivative_eq_critical_product z (z i)
    rw [←hζ] at h
    simpa only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
      v.mark_eq,dist_eq_norm,Nat.cast_add,Nat.cast_one,Q,P,n,D] using h
  have hgain := v.reciprocal_determinant_gain hm ζ hζ
  change n/Q≤(Real.sqrt s)^m at hgain
  have hg : b≤(n/Q)*‖P.eval (x:ℂ)‖ := by
    dsimp only [b,Q,P,n]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : (m:ℝ)≤(m:ℝ)+1) (norm_nonneg _)) hQ.le
  have hexp : n/Q≤Real.exp ((m:ℝ)*(s-1)/2) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg s) (by simpa only [one_mul,one_pow] using sqrt_exp hs 1) m
    rw [←Real.exp_nat_mul] at hh
    exact hgain.trans (hh.trans_eq (by congr 1;ring))
  have hgauss (hxr : x≤6/25) : ‖P.eval (x:ℂ)‖≤Real.exp (n*x^2/2) := by
    simpa only [Complex.norm_of_nonneg hx,Nat.cast_add,Nat.cast_one,P,n] using
      normalized_gaussian_disk z v.total v.median (x:ℂ) (by simpa only [Complex.norm_of_nonneg hx] using hxr)
  refine ⟨?_,?_,?_⟩
  · have hsum := Finset.sum_le_sum (s:=Finset.univ) fun j _=>norm_sub_le (x:ℂ) (z j)
    simp only [Complex.norm_of_nonneg hx, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,v.total] at hsum
    have hz : ‖P.eval (x:ℂ)‖≤(1+x)^(m+1) := by
      have h := prod_le_mean_pow Finset.univ (fun j=>‖(x:ℂ)-z j‖) (by simp) (fun j _=>norm_nonneg _)
      simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
      have hmean : (∑j,‖(x:ℂ)-z j‖)/n≤1+x := (div_le_iff₀ hn).mpr (by dsimp only [n];linarith only [hsum])
      simpa only [P,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using
        h.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _=>norm_nonneg _) hn.le) hmean (m+1))
    have hprod := hg.trans (mul_le_mul hgain hz (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
    rw [pow_succ,←mul_assoc,←mul_pow,mul_comm (Real.sqrt s) (1+x)] at hprod
    have he := pow_le_pow_left₀ (mul_nonneg (by linarith only [hx]) (Real.sqrt_nonneg s)) (sqrt_exp hs (1+x)) m
    rw [←Real.exp_nat_mul] at he
    have HH := hprod.trans (mul_le_mul_of_nonneg_right he (by linarith only [hx]))
    rw [mul_comm (1+x)]
    exact HH.trans_eq (by congr 2;ring)
  · intro hxr
    exact hg.trans ((mul_le_mul hexp (hgauss hxr) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [←Real.exp_add];congr 1;ring))
  · intro G w hG hw hgap hxr
    by_cases high : G≤D
    · apply le_trans _ (le_max_left _ _)
      have hfrac : n/Q≤1/G := by rw [hQD];field_simp;exact high
      exact hg.trans ((mul_le_mul hfrac (hgauss (by linarith only [hxr])) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    · apply le_trans _ (le_max_right _ _)
      have h := v.real_drift_radial_defect hm ζ hζ
      change (m:ℝ)*(a-(mean (reciprocalFamily a ζ)).re-ω)≤D-D⁻¹ at h
      have hw' : w≤ω := by
        by_contra! bad
        nlinarith only [mul_lt_mul_of_pos_left bad hmR,h,hgap,le_of_not_ge high,inv_nonneg.mpr (zero_le_one.trans hD)]
      have hrad := median_radial_gaussian_disk_fifty_two (by omega : 0<m+1) z v.total v.median hw
        (by simpa only [Nat.cast_add,Nat.cast_one] using hw') (x:ℂ) (by simpa only [Complex.norm_of_nonneg hx] using hxr)
      simp only [Complex.norm_of_nonneg hx,Nat.cast_add,Nat.cast_one] at hrad
      exact hg.trans ((mul_le_mul hexp hrad (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [←Real.exp_add];dsimp only [n];congr 1;ring))

end Borcea.MediumShape
