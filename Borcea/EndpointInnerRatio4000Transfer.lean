import Borcea.EndpointInnerRatioPhysics

namespace Borcea
open BorceaVariance MeasureTheory InnerRatioGrid

/-- The direct curvature, derivative interpolation and deleted-factor
bounds exclude the inner positive ratio window together. -/
theorem EndpointViolation.inner_ratio_from4000_of_receipts {m : ℕ} (hm : 4000≤m) (hmU : m≤6000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (box0 : ∃ c : Cover, c.check (9/2) ⟨⟨1/10,21/200⟩,⟨1/6,2/5⟩,⟨791/20,1323/20⟩⟩ = true)
    (box1 : ∃ c : Cover, c.check (7/2) ⟨⟨1/10,21/200⟩,⟨2/5,3/5⟩,⟨791/20,1323/20⟩⟩ = true)
    (box2 : ∃ c : Cover, c.check (9/2) ⟨⟨21/200,11/100⟩,⟨1/6,2/5⟩,⟨1089/25,363/5⟩⟩ = true)
    (box3 : ∃ c : Cover, c.check (7/2) ⟨⟨21/200,11/100⟩,⟨2/5,3/5⟩,⟨1089/25,363/5⟩⟩ = true)
    (box4 : ∃ c : Cover, c.check (9/2) ⟨⟨11/100,3/25⟩,⟨1/6,2/5⟩,⟨477/10,432/5⟩⟩ = true)
    (box5 : ∃ c : Cover, c.check (7/2) ⟨⟨11/100,3/25⟩,⟨2/5,3/5⟩,⟨477/10,432/5⟩⟩ = true)
    (box6 : ∃ c : Cover, c.check (9/2) ⟨⟨3/25,7/50⟩,⟨1/6,2/5⟩,⟨5647/100,11761/100⟩⟩ = true)
    (box7 : ∃ c : Cover, c.check (7/2) ⟨⟨3/25,7/50⟩,⟨2/5,3/5⟩,⟨5647/100,11761/100⟩⟩ = true)
    (box8 : ∃ c : Cover, c.check (9/2) ⟨⟨7/50,17/100⟩,⟨1/6,2/5⟩,⟨7613/100,17341/100⟩⟩ = true)
    (box9 : ∃ c : Cover, c.check (7/2) ⟨⟨7/50,17/100⟩,⟨2/5,3/5⟩,⟨7613/100,17341/100⟩⟩ = true)
    (box10 : ∃ c : Cover, c.check (9/2) ⟨⟨17/100,1/5⟩,⟨1/6,2/5⟩,⟨11097/100,240⟩⟩ = true)
    (box11 : ∃ c : Cover, c.check (7/2) ⟨⟨17/100,1/5⟩,⟨2/5,3/5⟩,⟨11097/100,240⟩⟩ = true)
    (box12 : ∃ c : Cover, c.check (11/2) ⟨⟨1/5,6/25⟩,⟨1/6,3/5⟩,⟨7539/50,1728/5⟩⟩ = true)
    (box13 : ∃ c : Cover, c.check (11/2) ⟨⟨6/25,7/25⟩,⟨1/6,3/5⟩,⟨7031/50,47041/100⟩⟩ = true)
    (box14 : ∃ c : Cover, c.check (11/2) ⟨⟨7/25,33/100⟩,⟨1/6,3/5⟩,⟨4432/25,3267/5⟩⟩ = true)
    (box15 : ∃ c : Cover, c.check (11/2) ⟨⟨33/100,9/25⟩,⟨1/6,3/5⟩,⟨23551/100,3888/5⟩⟩ = true)
    (box16 : ∃ c : Cover, c.check (11/2) ⟨⟨9/25,19/50⟩,⟨1/6,3/5⟩,⟨27221/100,4332/5⟩⟩ = true)
    (ha : 1/10≤a) (hA : a≤38/100)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  let ρ := μ/(a*s)
  let Y := a^2*((m:ℝ)*s)
  have hp := v.radius_pos
  have hmR : (4000:ℝ)≤m := by exact_mod_cast hm
  have hmU' : (m:ℝ)≤6000 := by exact_mod_cast hmU
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  have hf := v.floor;rw [←hζ,v.mark_eq] at hf
  have hsf : 1/(1+a)^2≤s := by
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using hf
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one (by omega) a ζ (fun j=>by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))).le
  have hρ : μ=ρ*a*s := by dsimp [ρ];field_simp
  have hρlo : 1/6≤ρ := (le_div_iff₀ (mul_pos hp hs)).mpr (by change a*s/6≤μ at hlo;linarith only [hlo])
  have hlevels := InnerRatioGrid.log_levels hm v ζ hζ ha (by linarith only [hA])
  by_cases high : 3/5≤ρ
  · have hAs := (v.compact_mass_floor (by omega) ha (by linarith only [hA]) ζ hζ).1
    change 99/1000≤a*s at hAs
    have hYlo : 38≤(m:ℝ)*a^2*s := by nlinarith only [mul_le_mul hmR (mul_le_mul ha hAs (by norm_num) hp.le) (by norm_num) hmp.le]
    have hi := weighted_quadratic_integral_price (by omega : 0<m) q hp.le (T:=38) (P:=3/5) (by norm_num) (by norm_num)
      (by norm_num;exact hYlo) (by push_cast;change 3/5*a*s≤μ;nlinarith only [hρ,mul_le_mul_of_nonneg_right high (mul_nonneg hp.le hs.le)])
    have hc : (5/3:ℚ)*EndpointProfile.integralPrice 38 (3/5-1/2) (3/5)<1/2 := by decide +kernel
    have hc' := (Rat.cast_lt (K:=ℝ)).mpr hc
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at hc'
    have H := direct_floor hm v ζ hζ (v.signed_core_radius (by omega) ζ hζ)
    have den : 400≤((m:ℝ)+1)*a := by nlinarith only [mul_le_mul (by linarith only [hmR] : (4000:ℝ)≤(m:ℝ)+1) ha (by norm_num) (by positivity)]
    linarith only [H,hi,hc',hA,one_div_le_one_div_of_le (by norm_num : 0<(400:ℝ)) den,
      one_div_le_one_div_of_le (by norm_num : 0<(4000:ℝ)) hmR]
  have hμ (u : ℝ) (h : ρ≤u) (hu : 0≤u) : μ≤u*a := by
    nlinarith only [hρ,mul_le_mul_of_nonneg_right h (mul_nonneg hp.le hs.le),mul_le_mul_of_nonneg_left hs1 (mul_nonneg hu hp.le)]
  have H₇ := hlevels.1
  have H₉ (h : ρ≤2/5) := hlevels.2.1 (hμ _ h (by norm_num))
  have H₁₁ (h : 1/5≤a) := hlevels.2.2 h (hμ _ (le_of_not_ge high) (by norm_num))
  have row (l A p P T U L : ℚ) (hab : (l:ℝ)≤a ∧ a≤A) (hl : 0≤(l:ℝ)) (hA' : (A:ℝ)≤1/2)
      (hrb : (p:ℝ)≤ρ ∧ ρ≤P) (hU : 6000*(A:ℝ)^2≤U)
      (hT : ((A:ℝ)≤6/25 ∧ (T:ℝ)≤4000*(l:ℝ)^2*(1-(A:ℝ)^2)) ∨
         (T:ℝ)*(1+(A:ℝ))^2≤4000*(l:ℝ)^2)
      (hlog : Real.log ‖originProduct q a 1‖≤-(L:ℝ))
      (certificate : ∃ c : Cover, c.check L ⟨⟨l,A⟩,⟨p,P⟩,⟨T,U⟩⟩=true) : False := by
    have hpA := hp.le.trans hab.2
    have hlo2 := pow_le_pow_left₀ hl hab.1 2
    have hhi2 := pow_le_pow_left₀ hp.le hab.2 2
    have hupper : Y≤U := by
      dsimp [Y];nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hmU' hhi2 (sq_nonneg a) (by norm_num)) hs.le,
        mul_le_mul_of_nonneg_left hs1 (mul_nonneg (by norm_num : (0:ℝ)≤6000) (sq_nonneg (A:ℝ))),hU]
    have hlow : (T:ℝ)≤Y := by
      rcases hT with ⟨h24,hT⟩ | hT
      · have h := v.inner_reciprocal_moment (by omega) (hab.2.trans h24) ζ hζ
        have hlog := (Real.le_log_iff_exp_le (by positivity : 0<(m:ℝ)+1)).mpr
          (Real.exp_one_lt_three.le.trans (by linarith only [hmR]))
        have hh := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
        change _≤(m:ℝ)*(s-1+Real.log (1+a^2)) at h
        have hsl : 1-(A:ℝ)^2≤s := by
          apply (mul_le_mul_iff_right₀ hmp).mp
          nlinarith only [hlog,h,mul_le_mul_of_nonneg_left hh hmp.le,mul_le_mul_of_nonneg_left hhi2 hmp.le]
        dsimp [Y];nlinarith only [hT,mul_le_mul_of_nonneg_right hsl (mul_nonneg (by norm_num : (0:ℝ)≤4000) (sq_nonneg (l:ℝ))),
          mul_le_mul_of_nonneg_right (mul_le_mul hmR hlo2 (sq_nonneg _) hmp.le) hs.le]
      · have hsl : 1≤(1+(A:ℝ))^2*s := by
          have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith only [hab.2] : 1+a≤1+(A:ℝ)) 2) hs.le
          linarith only [hh,(div_le_iff₀ (by positivity)).mp hsf]
        apply (mul_le_mul_iff_right₀ (by positivity : 0<(1+(A:ℝ))^2)).mp
        dsimp [Y]
        nlinarith only [hT,mul_le_mul_of_nonneg_left hsl (mul_nonneg (by norm_num : (0:ℝ)≤4000) (sq_nonneg (l:ℝ))),
          mul_le_mul_of_nonneg_right (mul_le_mul hmR hlo2 (sq_nonneg _) hmp.le) (mul_nonneg hs.le (sq_nonneg (1+(A:ℝ))))]
    obtain ⟨c,hc⟩ := certificate
    obtain ⟨d,hd,hr,hy,hpcheck⟩ := c.sound ⟨⟨l,A⟩,⟨p,P⟩,⟨T,U⟩⟩ hrb ⟨hlow,hupper⟩ hc
    have had : d.radius.Contains a := hd ▸ hab
    have H := integral_le_price (by omega) v ζ hζ d L had hr hy (hd ▸ hA') rfl hρ hlog
    have LL := allowance_le_integral hm v ζ hζ d had ha (by linarith only [hA]) hy rfl
    exact (not_lt_of_ge (LL.trans H)) ((Rat.cast_lt (K:=ℝ)).mpr hpcheck)
  by_cases h0 : a≤21/200
  · by_cases hr : ρ≤2/5
    · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [ha,h0]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₉ hr) box0
    exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [ha,h0]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₇) box1
  by_cases h1 : a≤11/100
  · by_cases hr : ρ≤2/5
    · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h0,h1]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₉ hr) box2
    exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h0,h1]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₇) box3
  by_cases h2 : a≤3/25
  · by_cases hr : ρ≤2/5
    · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h1,h2]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₉ hr) box4
    exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h1,h2]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₇) box5
  by_cases h3 : a≤7/50
  · by_cases hr : ρ≤2/5
    · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h2,h3]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₉ hr) box6
    exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h2,h3]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₇) box7
  by_cases h4 : a≤17/100
  · by_cases hr : ρ≤2/5
    · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h3,h4]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₉ hr) box8
    exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h3,h4]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₇) box9
  by_cases h5 : a≤1/5
  · by_cases hr : ρ≤2/5
    · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h4,h5]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₉ hr) box10
    exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h4,h5]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; exact H₇) box11
  by_cases h6 : a≤6/25
  · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h5,h6]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by left;constructor <;> norm_num) (by norm_num; apply H₁₁; linarith only [le_of_not_ge h5]) box12
  by_cases h7 : a≤7/25
  · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h6,h7]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by right <;> norm_num) (by norm_num; apply H₁₁; linarith only [le_of_not_ge h6]) box13
  by_cases h8 : a≤33/100
  · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h7,h8]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by right <;> norm_num) (by norm_num; apply H₁₁; linarith only [le_of_not_ge h7]) box14
  by_cases h9 : a≤9/25
  · exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h8,h9]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by right <;> norm_num) (by norm_num; apply H₁₁; linarith only [le_of_not_ge h8]) box15
  exact row _ _ _ _ _ _ _ (by constructor <;> norm_num <;> linarith only [le_of_not_ge h9,hA]) (by norm_num) (by norm_num)
        (by constructor <;> norm_num <;> first | exact hρlo | exact le_of_not_ge high | linarith only [hr]) (by norm_num)
        (by right <;> norm_num) (by norm_num; apply H₁₁; linarith only [le_of_not_ge h9]) box16

end Borcea
