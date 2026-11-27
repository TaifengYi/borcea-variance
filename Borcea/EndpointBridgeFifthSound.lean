import Borcea.EndpointBridgeFifthPrices
import Borcea.EndpointBridgeFockDeterminant

namespace Borcea.CompactFock.Fifth
open BorceaVariance SmallMassGrid FiniteCells

structure Bounds {m : ℕ} (z : Fin (m+1)→ℂ) (i : Fin (m+1)) (a : ℝ) (μ : ℂ)
    (l A N M T U ε : ℚ) : Prop where
  radius_pos : 0<(l:ℝ)
  radius_lo : (l:ℝ)≤a
  radius_tenth : 1/10≤a
  radius_hi : a≤A
  radius_fifth : (A:ℝ)≤1/5
  n_pos : 0<(N:ℝ)
  n_lo : (N:ℝ)≤(m:ℝ)+1
  n_hi : (m:ℝ)+1≤M
  n_marked : (N:ℝ)≤‖(rootPoly z).derivative.eval (z i)‖
  mass : (⟨T,U⟩ : Interval).Contains ((m:ℝ)*a^2)
  mass_max : U≤16
  real_lo : 0≤μ.re
  real_hi : μ.re≤3/4*a
  imaginary : |μ.im|≤(∑j,|‖z j‖-1|)/((m:ℝ)+1)+ε

theorem Bounds.small {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l A N M T U ε h k : ℚ} (b : Bounds z i a (mean (reciprocalFamily a ζ)) l A N M T U ε)
    (j : ℕ) (hj : j≤128) (hi : |(mean (reciprocalFamily a ζ)).im|≤h)
    (hk : 0<(k:ℝ)) (hr : A*(1-node j+k)≤6/25)
    (hE : ordinaryExponent l A U (node j) k<256)
    (cost : smallImagPrice l A N T U h j k<1) : False := by
  let μ := mean (reciprocalFamily a ζ)
  have ht : 0≤(node j:ℝ) := by simp [node]; positivity
  have ht1 : (node j:ℝ)≤1 := by dsimp only [node];push_cast;exact (div_le_one (by norm_num)).mpr (by exact_mod_cast hj)
  have hR : (⟨0,3/4⟩ : Interval).Contains (μ.re/a) := by
    constructor
    · simpa using div_nonneg b.real_lo v.radius_pos.le
    · push_cast;exact (div_le_iff₀ v.radius_pos).mpr b.real_hi
  have hI : (⟨-h/l,h/l⟩ : Interval).Contains (μ.im/a) := by
    have hh : |μ.im/a|≤(h:ℝ)/(l:ℝ) := by
      rw [abs_div,abs_of_pos v.radius_pos]
      exact div_le_div₀ ((abs_nonneg _).trans hi) hi b.radius_pos b.radius_lo
    have hb := abs_le.mp hh
    simpa only [Interval.Contains,Rat.cast_div,Rat.cast_neg,neg_div] using hb
  have hter := signed_ordinary_cost hm v μ b.radius_lo b.radius_hi (b.radius_fifth.trans (by norm_num))
    b.n_pos b.n_lo b.mass hR hI ht ht1 hk (by simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hr) hE
  have hsum := signed_prefix_lower hm v ζ hζ b.radius_pos.le b.radius_lo b.radius_tenth
    b.radius_hi b.radius_fifth b.n_pos b.n_marked b.mass.2 b.mass_max hj
  have hc := (Rat.cast_lt (K:=ℝ)).mpr cost
  simp only [smallImagPrice,prefixCost,Rat.cast_add,Rat.cast_mul,Rat.cast_one] at hc
  linarith only [hter,hsum,hc]

theorem Bounds.large {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l A N M T U ε lo hi r : ℚ} (b : Bounds z i a (mean (reciprocalFamily a ζ)) l A N M T U ε)
    (j : ℕ) (hj : j≤128) (hlo : (lo:ℝ)≤|(mean (reciprocalFamily a ζ)).im|)
    (hhi : |(mean (reciprocalFamily a ζ)).im|≤hi) (hr : 0<(r:ℝ))
    (hwr : A*(1-node j)+r≤1/10) (hw : ε≤lo)
    (hE : radialExponent A N M (node j) r (lo-ε)<256)
    (cost : largeImagPrice l A N M U ε lo hi j r<1) : False := by
  let μ := mean (reciprocalFamily a ζ)
  have ht : 0≤(node j:ℝ) := by simp [node];positivity
  have ht1 : (node j:ℝ)≤1 := by dsimp only [node];push_cast;exact (div_le_one (by norm_num)).mpr (by exact_mod_cast hj)
  have hD : (⟨⟨0,3/4*A⟩,⟨-hi,hi⟩⟩ : QuarticEndpoint.I.CBox).Contains μ := by
    refine ⟨⟨by simpa using b.real_lo,?_⟩,?_⟩
    · push_cast
      linarith only [b.real_hi,b.radius_hi]
    · simpa only [Interval.Contains,Rat.cast_neg] using abs_le.mp hhi
  have hter := signed_radial_cost (by omega : 0<m) v μ b.radius_lo b.radius_hi
    b.n_pos b.n_lo b.n_hi hD ht ht1 hr (by simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hwr)
    (w:=lo-ε) (by exact_mod_cast sub_nonneg.mpr hw)
    (by push_cast;linarith only [b.imaginary,hlo]) hE
  have hsum := signed_prefix_lower hm v ζ hζ b.radius_pos.le b.radius_lo b.radius_tenth
    b.radius_hi b.radius_fifth b.n_pos b.n_marked b.mass.2 b.mass_max hj
  have hc := (Rat.cast_lt (K:=ℝ)).mpr cost
  simp only [largeImagPrice,prefixCost,Rat.cast_add,Rat.cast_mul,Rat.cast_one] at hc
  linarith only [hter,hsum,hc]

theorem degree300 (z : Fin 300→ℂ) (i : Fin 300) (a : ℝ) (v : EndpointViolation z i a)
    (ζ : Fin 299→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hu : a≤1/5) : False := by
  by_cases h : a≤19/100
  · exact nineteen_hundredths_at_degree300 v ha h ζ hζ
  have hL := le_of_not_ge h
  let μ := mean (reciprocalFamily a ζ)
  let D := ∏j,‖(a:ℂ)-ζ j‖
  have hD := (degree300_fifth_determinant v ha hu ζ hζ).le
  have hs := drift_at_determinant_bound (m:=299) le_rfl v ζ hζ hu hD
    (ε:=26/10000) (by norm_num)
  have h1 : 1≤D := Finset.one_le_prod fun j _=>by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by
      rw [←hζ]
      change ζ j ∈ List.ofFn ζ
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have b : Bounds (m:=299) z i a μ (19/100) (1/5) 300 300 (299*(19/100)^2)
      (299*(1/5)^2) (26/10000) := by
    refine ⟨by norm_num,by simpa using hL,ha,by simpa using hu,by norm_num,by norm_num,
      by norm_num,by norm_num,?_,?_,by norm_num,hs.1,hs.2.1,?_⟩
    · rw [fock_marked_derivative (m:=299) v ζ hζ]
      push_cast
      change 300≤((299:ℝ)+1)*D
      linarith only [h1]
    · simp only [Interval.Contains,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
      constructor
      · nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(19/100:ℝ)) hL 2]
      · nlinarith only [pow_le_pow_left₀ v.radius_pos.le hu 2]
    · simpa using hs.2.2.2
  by_cases im : |μ.im|≤1/4
  · exact b.small le_rfl v ζ hζ 76 (by decide) (by simpa using im) (by norm_num)
      (by norm_num [node]) (by norm_num [ordinaryExponent,node]) degree300_small
  by_cases h3 : |μ.im|≤3/10
  · exact b.large le_rfl v ζ hζ 107 (by decide) (by simpa using (le_of_not_ge im))
      (by simpa using h3) (by norm_num) (by norm_num [node]) (by norm_num)
      (by norm_num [radialExponent,node]) degree300_first
  by_cases h4 : |μ.im|≤45/100
  · exact b.large le_rfl v ζ hζ 100 (by decide) (by simpa using (le_of_not_ge h3))
      (by simpa using h4) (by norm_num) (by norm_num [node]) (by norm_num)
      (by norm_num [radialExponent,node]) degree300_second
  exact b.large le_rfl v ζ hζ 75 (by decide) (by simpa using (le_of_not_ge h4))
    (by simpa using hs.2.2.1) (by norm_num) (by norm_num [node]) (by norm_num)
    (by norm_num [radialExponent,node]) degree300_third

end Borcea.CompactFock.Fifth
