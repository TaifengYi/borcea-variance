import Borcea.EndpointExteriorDriftRadial
import Borcea.ExteriorTailIntegral

namespace Borcea

private lemma drift_log_linear {u v c : ℝ} (hv : 0≤v) (hu : v≤u)
    (hc : 1≤(1+v)*c) (he : 1+v≤Real.exp (c*v)) :
    Real.log (1+u)≤c*u := by
  apply (Real.log_le_iff_le_exp (by linarith)).mpr
  rw [show c*u=c*v+c*(u-v) by ring,Real.exp_add]
  have h1 := Real.add_one_le_exp (c*(u-v))
  have h0 : 0≤c := by
    by_contra! hn; nlinarith only [hc,mul_neg_of_pos_of_neg (show 0<1+v by linarith) hn]
  apply le_trans _ (mul_le_mul he h1 (by nlinarith only [mul_nonneg h0 (sub_nonneg.mpr hu)]) (Real.exp_pos _).le)
  nlinarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hu)]

private theorem drift_weighted_integral {a K c : ℝ} (ha : 6≤a) (hk : 0≤K) (hcp : 4≤c)
    (hweight : K/c≤21/4) (s : Multiset ℂ)
    (hs : ∀ u : ℝ, 3/2≤u → u≤a →
      ‖(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖≤Real.exp (-c*u)) :
    K*(4/3)*‖∫ u : ℝ in (3/2)..a, (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖≤1/32 := by
  have hc : 0<c := by linarith
  have hap : 0<a := by linarith
  have hcont : Continuous (fun u : ℝ => u*Real.exp (-c*u)) := by fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume)
    (f:=fun u : ℝ => (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod)
    (g:=fun u : ℝ => u*Real.exp (-c*u)) (by linarith : 3/2≤a)
    (Filter.Eventually.of_forall (fun u hu => by
      have h0 : 0≤u := by linarith [hu.1]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hs u hu.1.le hu.2) h0)) (hcont.intervalIntegrable _ _)
  have hI := hint.trans (integral_linear_exp hap.le hc)
  have hInv : 1/c≤1/4 := (div_le_iff₀ hc).mpr (by linarith)
  have heq : K*(4/3)*((3/2)/c+1/c^2)=(4/3)*(K/c)*(3/2+1/c) := by field_simp
  have hfac : K*(4/3)*((3/2)/c+1/c^2) ≤ 49/4 := by
    rw [heq]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left hweight (by norm_num : (0:ℝ)≤4/3))
      (add_le_add_right hInv (3/2)) (by positivity : 0≤3/2+1/c) (by norm_num : (0:ℝ)≤4/3*(21/4))]
  have hpow : Real.exp (-c*(3/2)) ≤ 1/400 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    have he := Real.sum_le_exp_of_nonneg (x:=(6:ℝ)) (by norm_num) 15
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [he] : (400:ℝ)≤Real.exp 6).trans
      (Real.exp_le_exp.mpr (by linarith only [hcp])))
  apply (mul_le_mul_of_nonneg_left hI (by positivity : 0≤K*(4/3))).trans
  rw [←mul_assoc]
  exact (mul_le_mul hfac hpow (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- Beyond 1.5 the scaled exponent K/5−1/6 controls the weighted integral
uniformly for marks from six onwards. -/
theorem exterior_signed_drift_tail {n : ℕ} (hn : 2≤n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6≤a) (hK : 21≤((n:ℝ)-1)/a) (hmean : ∑ j, ‖z j‖=n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w)
    (w : ℂ) (hw : w∈(rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (3/2)..a,
      (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 1/32 := by
  intro s
  let K := ((n:ℝ)-1)/a
  let c := K/5-1/6
  change 21≤K at hK
  have hcp : 4≤c := by dsimp [c]; linarith only [hK]
  have hc : 0<c := by linarith
  have hk : 0≤K := by linarith
  have hap : 0<a := by linarith
  have hs (u : ℝ) (hu : 3/2≤u) (hua : u≤a) :
      ‖(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖≤Real.exp (-c*u) := by
    have h0 : 0≤u := by linarith
    have hdiv : u/a≤u/6 := div_le_div_of_nonneg_left h0 (by norm_num) ha
    by_cases h4 : u≤4
    · have hh := (exterior_drift_middle_radial hn z ha (by linarith : 1≤u) h4 hmean hsep).2 w hw
      apply hh.trans (Real.exp_le_exp.mpr _)
      have he := Real.sum_le_exp_of_nonneg (x:=(19/20:ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      have hl := drift_log_linear (v:=3/2) (c:=19/30) (by norm_num) hu (by norm_num)
        (by norm_num; linarith only [he])
      have hf : u/5≤u-u/a-Real.log (1+u) := by linarith only [hdiv,hl]
      dsimp only [c]
      change -K*(u-u/a-Real.log (1+u))+u/a≤ -(K/5-1/6)*u
      nlinarith only [mul_le_mul_of_nonneg_left hf hk,hdiv]
    · have hh := (exterior_drift_long_radial hn z ha (le_of_not_ge h4) hua hmean hsep).2 w hw
      apply hh.trans (Real.exp_le_exp.mpr _)
      have he := Real.sum_le_exp_of_nonneg (x:=(28/15:ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      have hl := drift_log_linear (v:=4) (c:=7/15) (by norm_num) (le_of_not_ge h4) (by norm_num)
        (by norm_num; linarith only [he])
      have hf : u/5≤u-2*u/a-Real.log (1+u) := by rw [mul_div_assoc]; linarith only [hdiv,hl]
      change -K*(u-2*u/a-Real.log (1+u))+u/a≤ -(K/5-1/6)*u
      nlinarith only [mul_le_mul_of_nonneg_left hf hk,hdiv]
  exact drift_weighted_integral ha hk hcp ((div_le_iff₀ hc).mpr (by dsimp [c]; linarith only [hK])) s hs

/-- For a marked radius of at least thirteen the same bulk budget is valid
starting at ratio twelve. -/
theorem exterior_signed_drift_tail_twelve {n : ℕ} (hn : 2≤n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 13≤a) (hK : 47/4≤((n:ℝ)-1)/a) (hmean : ∑ j, ‖z j‖=n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w)
    (w : ℂ) (hw : w∈(rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (3/2)..a,
      (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 1/32 := by
  intro s
  let K := ((n:ℝ)-1)/a
  let c := (7/20)*K-1/10
  change 47/4≤K at hK
  have hcp : 4≤c := by dsimp [c]; linarith only [hK]
  have hc : 0<c := by linarith
  have hk : 0≤K := by linarith
  have hap : 0<a := by linarith
  apply drift_weighted_integral (by linarith : 6≤a) hk hcp ((div_le_iff₀ hc).mpr (by dsimp only [c]; linarith only [hK])) s
  intro u hu hua
  have hup : 0≤u := by linarith
  have hdiv : u/a≤u/13 := div_le_div_of_nonneg_left hup (by norm_num) ha
  by_cases h23 : u≤23/10
  · have he := Real.sum_le_exp_of_nonneg (x:=(37/40:ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    have hl := drift_log_linear (v:=3/2) (c:=37/60) (by norm_num) hu (by norm_num)
      (by norm_num; linarith only [he])
    have hcoef : 13/14≤a/(a+1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hf : (7/20)*u≤(a/(a+1))*(u-Real.log (1+u)) := by
      have h0 : 0≤u-Real.log (1+u) := by linarith only [hup,hl]
      nlinarith only [mul_le_mul_of_nonneg_right hcoef h0,hl,hup]
    have ht := (exterior_local_radial_extended hn z (by linarith) hup h23 hmean hsep).2 w hw
    have hd : 0<1-u/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith))
    have hi : (1-u/a)⁻¹≤Real.exp (u/10) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
      have he' : (1-u/a)⁻¹-1=u/(a-u) := by field_simp [show a-u≠0 by linarith]; ring
      rw [he'] at h
      exact (Real.log_le_iff_le_exp (inv_pos.mpr hd)).mp
        (h.trans (div_le_div_of_nonneg_left hup (by norm_num) (by linarith)))
    rw [div_eq_mul_inv] at ht
    apply ht.trans ((mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans ?_)
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -K*(a/(a+1))*(u-Real.log (1+u))+u/10≤ -c*u
    dsimp [c]; nlinarith only [mul_le_mul_of_nonneg_left hf hk]
  · by_cases h4 : u≤4
    · have hh := (exterior_drift_middle_radial hn z (by linarith) (by linarith : 1≤u) h4 hmean hsep).2 w hw
      apply hh.trans (Real.exp_le_exp.mpr _)
      have he := Real.sum_le_exp_of_nonneg (x:=(253/200:ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      have hl := drift_log_linear (v:=23/10) (c:=11/20) (by norm_num) (le_of_not_ge h23) (by norm_num)
        (by norm_num; linarith only [he])
      have hf : (7/20)*u≤u-u/a-Real.log (1+u) := by linarith only [hdiv,hl,hup]
      change -K*(u-u/a-Real.log (1+u))+u/a≤ -c*u
      dsimp [c]; nlinarith only [mul_le_mul_of_nonneg_left hf hk,hdiv,hup]
    · have hh := (exterior_drift_long_radial hn z (by linarith) (le_of_not_ge h4) hua hmean hsep).2 w hw
      apply hh.trans (Real.exp_le_exp.mpr _)
      have he := Real.sum_le_exp_of_nonneg (x:=(28/15:ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      have hl := drift_log_linear (v:=4) (c:=7/15) (by norm_num) (le_of_not_ge h4) (by norm_num)
        (by norm_num; linarith only [he])
      have hf : (7/20)*u≤u-2*u/a-Real.log (1+u) := by rw [mul_div_assoc]; linarith only [hdiv,hl,hup]
      change -K*(u-2*u/a-Real.log (1+u))+u/a≤ -c*u
      dsimp [c]; nlinarith only [mul_le_mul_of_nonneg_left hf hk,hdiv,hup]

end Borcea
