import Borcea.EndpointMedianEnergyReal
import Borcea.EndpointCompactDirectCells

namespace Borcea
open Polynomial Finset BorceaVariance
open scoped ComplexConjugate

/-- The sharp joint bound for the value and derivative at a geometric
median, in coordinates with mean root radius one. -/
theorem median_energy_normalized {n : ℕ} (hn : 7≤n) (z : Fin n → ℂ)
    (htotal : ∑j,‖z j‖=n) (hmed : ∀ c : ℂ, (∑j,‖z j‖)≤∑j,dist (z j) c) :
    ‖(rootPoly z).eval 0‖^2 + ‖(rootPoly z).derivative.eval 0‖^2/n ≤ 1 := by
  classical
  let r (i : Fin n) := ‖z i‖
  have hr : r∈MedianEnergy.radii n := ⟨fun _=>norm_nonneg _,htotal⟩
  have hprod : ‖(rootPoly z).eval 0‖=∏j,r j := by simp [r,rootPoly,eval_prod,norm_prod]
  have hder : (rootPoly z).derivative.eval 0 = ∑i,∏j∈univ.erase i,-z j := by
    simp [rootPoly,derivative_prod_finset,eval_finsetSum,eval_prod]
  rw [hprod]
  by_cases zero : ∃ i,z i=0
  · obtain ⟨i,hi⟩ := zero
    have h := MedianEnergy.energy_boundary hn (fun _=>1) r (fun _=>by norm_num) hr
      (i:=i) (by simp [r,hi])
    have d := norm_sum_le univ (fun i => ∏j∈univ.erase i,-z j)
    have bound : ‖(rootPoly z).derivative.eval 0‖ ≤ MedianEnergy.signedOmit univ (fun _=>1) r := by
      simpa [hder,MedianEnergy.signedOmit,r,norm_prod] using d
    exact (add_le_add le_rfl (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) bound 2) (Nat.cast_nonneg n))).trans h
  have hnz j : z j≠0 := fun h => zero ⟨j,h⟩
  have hp j : 0<r j := norm_pos_iff.mpr (hnz j)
  let S := ∑j,(z j)⁻¹
  have hlog : (rootPoly z).derivative.eval 0 = -(∏j,-z j)*S := by
    rw [hder]
    dsimp only [S]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←mul_prod_erase univ (fun j=>-z j) (mem_univ i)]
    field_simp [hnz i]
  have hDn : ‖(rootPoly z).derivative.eval 0‖=(∏j,r j)*‖S‖ := by
    rw [hlog,norm_mul,norm_neg,norm_prod];simp [r]
  obtain ⟨u,hu,hrot⟩ := exists_rotating_unit (conj S)
  have hu' : u≠0 := by intro h;simp [h] at hu
  let y j := u*z j
  have hy j : ‖y j‖=r j := by simp [y,r,hu]
  have hym (c : ℂ) : (∑j,‖y j‖) ≤ ∑j,‖y j-c‖ := by
    have he j : ‖y j-c‖ = dist (z j) (c/u) := by
      dsimp only [y]
      rw [dist_eq_norm,←one_mul ‖z j-c/u‖,←hu,←norm_mul,mul_sub,
        mul_comm u (c/u),div_mul_cancel₀ _ hu']
    simpa only [he,hy,r] using hmed (c/u)
  obtain ⟨t,ht,hproj,htsum⟩ := median_directions y hym
  have hp' (j : Fin n) : t j=(y j).re/r j := by
    rw [hproj j (mul_ne_zero hu' (hnz j)),hy]
  have hpterm (j : Fin n) : (u*conj (z j)⁻¹).re=t j/r j := by
    rw [Complex.inv_def (z j),map_mul,Complex.conj_conj,Complex.conj_ofReal,
      ←mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hp']
    change (y j).re*((Complex.normSq (z j))⁻¹)=(y j).re/r j/r j
    rw [Complex.normSq_eq_norm_sq]
    dsimp only [r]
    ring
  have hSum : ∑j,t j/r j=‖S‖ := by
    have he := congrArg Complex.re hrot
    rw [Complex.norm_conj] at he
    simp only [S,map_sum,mul_sum,Complex.re_sum,hpterm,Complex.ofReal_re] at he
    exact he
  have hD : ‖(rootPoly z).derivative.eval 0‖ = MedianEnergy.signedOmit univ t r := by
    rw [hDn,←hSum,mul_sum]
    unfold MedianEnergy.signedOmit
    apply sum_congr rfl
    intro i _
    rw [←mul_prod_erase univ r (mem_univ i)]
    field_simp [(hp i).ne']
  rw [hD]
  exact MedianEnergy.real_energy hn r t hr ht htsum

/-- The geometric median supplies the boundary price used in the direct
compact certificate, with no polynomial value or derivative hypothesis. -/
theorem EndpointViolation.direct_sharp_boundary {m : ℕ} (hm : 6≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (q : Fin m→ℂ) {b : ℝ} (hb : ‖mean q‖≤b) :
    let P := rootPoly z
    ‖P.derivative.eval 0-(m:ℂ)*mean q*P.eval 0‖ / ((m:ℝ)+1)
      ≤ Real.sqrt (1/((m:ℝ)+1)+b^2) := by
  have h := median_energy_normalized (by omega : 7≤m+1) z v.total v.median
  simp only [Nat.cast_add,Nat.cast_one] at h
  simpa using direct_median_pair_boundary (n:=(m:ℝ)+1) (m:=(m:ℝ))
    (by positivity) (Nat.cast_nonneg _) (by linarith) hb h

theorem EndpointViolation.marked_direct_sharp_finite_row {m L : ℕ} (hm : 6≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (x O : ℕ→ℝ) (x0 : x 0=0) (x1 : x L=1)
    (hx0 : ∀j<L,0≤x j) (hx : ∀j<L,x j≤x (j+1)) {G b : ℝ} :
    let q := reciprocalFamily a ζ
    (Real.sqrt (secondMoment q))^m≤G →
    ‖mean q‖ ≤ b →
    (∀j<L,∀t∈Set.Icc (x j) (x (j+1)),directMajorant q a t≤O j) →
    G*Real.sqrt (1/((m:ℝ)+1)+b^2)+a^2*(∑j∈Finset.range L,(x (j+1)^2-x j^2)/2*O j)<1 →
    False := by
  intro q hG hμ hO hlt
  exact v.marked_direct_finite_row (by omega) ζ hζ x O x0 x1 hx0 hx hG
    (v.direct_sharp_boundary hm q hμ) hO hlt

end Borcea
