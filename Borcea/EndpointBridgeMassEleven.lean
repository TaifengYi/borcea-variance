import Borcea.EndpointBridgeMassElevenPrices
import Borcea.EndpointBridgeFifthSound

namespace Borcea.CompactFock.Fifth
open BorceaVariance FiniteCells SmallMassGrid

/-- Signed ordinary and radial derivative probes force critical mass above 11.9 on the whole fifth disk. -/
theorem mass_gt_eleven_nine {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hA : a≤1/5) : 119/10<(m:ℝ)*a^2 := by
  by_contra! hu
  let μ := mean (reciprocalFamily a ζ)
  let D := ∏j,‖(a:ℂ)-ζ j‖
  have hp := v.radius_pos
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith only [hmR]
  by_cases ha14 : a≤14/100
  · have H := (compact_mass_thresholds hm v ζ hζ ha hA).2.2.1 ha14
    linarith only [hu,H]
  have ht : (1079/100:ℝ)≤(m:ℝ)*a^2 := by
    have H := marked_tenth_mass_floor hm v ha hA ζ hζ
    linarith only [H]
  have hD := fock_determinant_limit hm v ζ hζ (l:=14/100) (c:=1/25) (A:=1/5) (N:=300)
    (U:=119/10) (H:=3/2) (by norm_num) (by push_cast; linarith only [ha14]) ha (by simpa using hA)
    (by norm_num) (by norm_num) (by push_cast;linarith only [hmR]) (by simpa using hu)
    (by norm_num) (by norm_num) (by
      push_cast
      have h30 : 30≤((m:ℝ)+1)*a := by
        nlinarith only [mul_le_mul (show (300:ℝ)≤(m:ℝ)+1 by linarith only [hmR]) ha (by norm_num) (by positivity)]
      linarith only [hA,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<30) h30,
        one_div_le_one_div_of_le (by norm_num : (0:ℝ)<299) hmR]) mass119_det
  have hh := drift_at_determinant_bound hm v ζ hζ hA hD.le (ε:=1/250) (by push_cast; norm_num; linarith only [hmR])
  have hone : 1≤D := Finset.one_le_prod fun j _=>by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hb {l A N M : ℚ} (hl : 0<(l:ℝ)) (hℓ : (l:ℝ)≤a) (hα : a≤A) (hα' : (A:ℝ)≤1/5)
      (hN : 0<(N:ℝ)) (hn : (N:ℝ)≤(m:ℝ)+1) (hM : (m:ℝ)+1≤M) :
      Bounds z i a μ l A N M (1079/100) (119/10) (1/250) := by
    refine ⟨hl,hℓ,ha,hα,hα',hN,hn,hM,?_,⟨by simpa using ht,by simpa using hu⟩,by norm_num,hh.1,hh.2.1,?_⟩
    · rw [fock_marked_derivative v ζ hζ]
      exact hn.trans (le_mul_of_one_le_right (by positivity) hone)
    · simpa using hh.2.2.2
  by_cases h18 : a≤18/100
  · have b := hb (l:=14/100) (A:=18/100) (N:=334) (M:=610) (by norm_num)
      (by push_cast; linarith only [ha14]) (by simpa using h18) (by norm_num) (by norm_num) (by
        push_cast
        by_contra! hbad
        have H := mul_le_mul (show (m:ℝ)≤333 by linarith) (pow_le_pow_left₀ hp.le h18 2) (sq_nonneg _) (by norm_num : (0:ℝ)≤333)
        have H' := marked_tenth_mass_floor hm v ha hA ζ hζ
        linarith only [H,H']) (by
        push_cast
        by_contra! hbad
        have H := mul_le_mul (show (609:ℝ)≤m by linarith) (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤14/100) (le_of_not_ge ha14) 2) (by norm_num) hm0.le
        linarith only [H,hu])
    by_cases s : |μ.im|≤228/1000
    · exact b.small hm v ζ hζ 81 (by decide) (by simpa using s) (by norm_num)
        (by norm_num [node]) (by norm_num [ordinaryExponent,node]) mass119_1_0
    by_cases h1 : |μ.im|≤3/10
    · exact b.large hm v ζ hζ 115 (by decide) (by simpa using (le_of_not_ge s))
        (by simpa using h1) (by norm_num) (by norm_num [node]) (by norm_num) (by norm_num [radialExponent,node]) mass119_1_1
    by_cases h2 : |μ.im|≤45/100
    · exact b.large hm v ζ hζ 107 (by decide) (by simpa using (le_of_not_ge h1))
        (by simpa using h2) (by norm_num) (by norm_num [node]) (by norm_num) (by norm_num [radialExponent,node]) mass119_1_2
    exact b.large hm v ζ hζ 85 (by decide) (by simpa using (le_of_not_ge h2))
        (by simpa using hh.2.2.1) (by norm_num) (by norm_num [node]) (by norm_num) (by norm_num [radialExponent,node]) mass119_1_3
  · have b := hb (l:=18/100) (A:=1/5) (N:=300) (M:=369) (by norm_num)
      (by push_cast; linarith only [h18]) (by simpa using hA) (by norm_num) (by norm_num) (by
        push_cast
        linarith only [hmR]) (by
        push_cast
        by_contra! hbad
        have H := mul_le_mul (show (368:ℝ)≤m by linarith) (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤18/100) (le_of_not_ge h18) 2) (by norm_num) hm0.le
        linarith only [H,hu])
    by_cases s : |μ.im|≤251/1000
    · exact b.small hm v ζ hζ 77 (by decide) (by simpa using s) (by norm_num)
        (by norm_num [node]) (by norm_num [ordinaryExponent,node]) mass119_2_0
    by_cases h1 : |μ.im|≤3/10
    · exact b.large hm v ζ hζ 110 (by decide) (by simpa using (le_of_not_ge s))
        (by simpa using h1) (by norm_num) (by norm_num [node]) (by norm_num) (by norm_num [radialExponent,node]) mass119_2_1
    by_cases h2 : |μ.im|≤45/100
    · exact b.large hm v ζ hζ 104 (by decide) (by simpa using (le_of_not_ge h1))
        (by simpa using h2) (by norm_num) (by norm_num [node]) (by norm_num) (by norm_num [radialExponent,node]) mass119_2_2
    exact b.large hm v ζ hζ 81 (by decide) (by simpa using (le_of_not_ge h2))
        (by simpa using hh.2.2.1) (by norm_num) (by norm_num [node]) (by norm_num) (by norm_num [radialExponent,node]) mass119_2_3

end Borcea.CompactFock.Fifth
