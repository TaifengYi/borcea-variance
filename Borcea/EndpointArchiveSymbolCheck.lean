import Borcea.EndpointArchiveSquare

namespace Borcea.ArchiveSymbol

/-- p/B ranges over four adjacent twentieths. -/
def ratioBox (p j b : ℕ) : Ival :=
  let n := scale*((p-j:ℕ):ℤ)*20
  let d₀ : ℤ := (20*p+b*j:ℕ)
  let d₁ : ℤ := (20*p+(b+1)*j:ℕ)
  ⟨n/d₁,-((-n)/d₀)⟩

noncomputable def ratio (p j : ℕ) (t : ℝ) := ((p-j:ℕ):ℝ)/((p:ℝ)+t*j)

private theorem ratio_mem (p j b : ℕ) (hp : 0<p) (t : ℝ)
    (hl : (b:ℝ)≤20*t) (hu : 20*t≤b+1) :
    (ratioBox p j b).Mem ((scale:ℝ)*ratio p j t) := by
  let n := scale*((p-j:ℕ):ℤ)*20
  let l : ℤ := (20*p+b*j:ℕ)
  let h : ℤ := (20*p+(b+1)*j:ℕ)
  have hl0 : 0<l := by dsimp [l]; positivity
  have hh0 : 0<h := by dsimp [h]; positivity
  have hpr : (0:ℝ)<p := by exact_mod_cast hp
  have ht : 0≤t := by linarith only [hl,Nat.cast_nonneg (α:=ℝ) b]
  let D := (p:ℝ)+t*j
  have hD : 0<D := by dsimp [D]; positivity
  have hnum : (0:ℝ)≤n := by dsimp [n,scale]; positivity
  have he : (scale:ℝ)*ratio p j t=(n:ℝ)/(20*D) := by
    dsimp [ratio,n]; push_cast; change (scale:ℝ)*(_/D)=_/_
    field_simp
  have lowD : (l:ℝ)≤20*D := by
    dsimp [l,D]; push_cast; nlinarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) j)]
  have highD : 20*D≤(h:ℝ) := by
    dsimp [h,D]; push_cast; nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) j)]
  have h0r : (0:ℝ)<h := by exact_mod_cast hh0
  have l0r : (0:ℝ)<l := by exact_mod_cast hl0
  rw [he]
  refine ⟨((le_div_iff₀ h0r).mpr (floor_mul_le n h hh0)).trans
    (div_le_div_of_nonneg_left hnum (by positivity) highD),?_⟩
  apply (div_le_div_of_nonneg_left hnum l0r lowD).trans
  apply (div_le_iff₀ l0r).mpr
  change (n:ℝ) ≤ ((-((-n)/l):ℤ):ℝ)*(l:ℝ)
  have hneg := floor_mul_le (-n) l hl0
  push_cast at hneg ⊢
  linarith only [hneg]

/-- The input and output coefficient enclosures retain the common adjacent
ratio when forming the coefficient of the linear multiplier C−w. -/
def step (p j b : ℕ) (r c : ℤ) (a : Ival) : Ival × Ival :=
  let t := ratioBox p j b
  let v := a.mul (.point r)
  (v.mul (((Ival.point c).mul t).shift (-scale)), v.mul t)

def intervals (p b : ℕ) (r c : ℤ) : ℕ → ℕ → Ival → List Ival
  | 0,_,_ => []
  | L+1,j,a =>
    let (u,v) := step p j b r c a
    u :: intervals p b r c L (j+1) v

noncomputable def coeff (p : ℕ) (R t : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => R*coeff p R t j*ratio p j t

noncomputable def symCoeff (p : ℕ) (R C t : ℝ) (j : ℕ) :=
  R*coeff p R t j*(C*ratio p j t-1)

noncomputable def observed (p : ℕ) (R C t : ℝ) : ℕ → ℕ → List ℝ
  | 0,_ => []
  | L+1,j => (scale:ℝ)*symCoeff p R C t j :: observed p R C t L (j+1)

private theorem intervals_cover {p b : ℕ} (hp : 0<p) (r c : ℤ) (t : ℝ)
    (hl : (b:ℝ)≤20*t) (hu : 20*t≤b+1) (L j : ℕ) {a : Ival}
    (ha : a.Mem ((scale:ℝ)*coeff p ((r:ℝ)/scale) t j)) :
    List.Forall₂ Ival.Mem (intervals p b r c L j a)
      (observed p ((r:ℝ)/scale) ((c:ℝ)/scale) t L j) := by
  induction L generalizing j a with
  | zero => exact .nil
  | succ L ih =>
    let R := (r:ℝ)/scale
    let C := (c:ℝ)/scale
    let v := a.mul (Ival.point r)
    have ht := ratio_mem p j b hp t hl hu
    have hs : (scale:ℝ)≠0 := by norm_num [scale]
    have hv : v.Mem ((scale:ℝ)*(R*coeff p R t j)) := by
      convert Ival.mul_mem ha (point_mem r) using 1
      dsimp [R]; field_simp
    have hC := Ival.shift_mem (Ival.mul_mem (point_mem c) ht) (-scale)
    apply List.Forall₂.cons
    · change (v.mul (((Ival.point c).mul (ratioBox p j b)).shift (-scale))).Mem _
      convert Ival.mul_mem hv hC using 1
      dsimp [symCoeff,R,C]
      push_cast
      field_simp
      ring
    · apply ih
      change (v.mul (ratioBox p j b)).Mem _
      convert Ival.mul_mem hv ht using 1
      dsimp [coeff,R]; field_simp

private theorem eval_observed (p : ℕ) (R C t : ℝ) (z : ℂ) (L j : ℕ) :
    evalR z (observed p R C t L j) =
      (scale:ℂ)*∑ k ∈ Finset.range L, (symCoeff p R C t (j+k):ℂ)*z^k := by
  induction L generalizing j with
  | zero => simp [observed,evalR]
  | succ L ih =>
    rw [observed,evalR,ih,Finset.sum_range_succ']
    simp only [pow_zero,mul_one,Nat.add_zero,Nat.add_succ,
      show ∀ k : ℕ,j+1+k=j+k+1 by omega,pow_succ,←Finset.sum_mul,←mul_assoc]
    push_cast; ring

private theorem telescope (p : ℕ) (R C t : ℝ) (z : ℂ) (k : ℕ) :
    ((C:ℂ)-(R:ℂ)*z)*(∑ j ∈ Finset.range k,(coeff p R t j:ℂ)*z^j) =
      (C:ℂ)+z*(∑ j∈Finset.range k,(symCoeff p R C t j:ℂ)*z^j)-
        (C:ℂ)*(coeff p R t k:ℂ)*z^k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,ih,pow_succ]
    dsimp [symCoeff,coeff]
    push_cast; ring

private theorem physical_row {H p : ℕ} (hp : 0<p) (R : ℝ) (z : ℂ) :
    endpointBetaRow H p 0 (-((H:ℂ)+2)*((R:ℂ)*z)/(p:ℂ)) =
      ∑ j∈Finset.range (p+1),(coeff p R ((p:ℝ)/((H:ℝ)+2)) j:ℂ)*z^j := by
  let B := (H:ℝ)+2
  have hB : 0<B := by dsimp [B]; positivity
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hc (j : ℕ) : coeff p R ((p:ℝ)/B) j =
      (p.descFactorial j:ℝ)*(B*R/(p:ℝ))^j/((H+2).ascFactorial j:ℝ) := by
    induction j with
    | zero => simp [coeff,Nat.ascFactorial]
    | succ j ih =>
      rw [coeff,ih,ratio,Nat.descFactorial_succ,Nat.ascFactorial_succ,pow_succ]
      have hD : 0<((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.ascFactorial_pos H.succ j
      have hBj : (0:ℝ)<B+j := by positivity
      have hrat : (p:ℝ)+p/B*j=(p:ℝ)*(B+j)/B := by field_simp
      rw [hrat]
      dsimp [B] at *
      push_cast at *
      field_simp
  apply Finset.sum_congr rfl
  intro j _
  change _ = (coeff p R ((p:ℝ)/B) j:ℂ)*z^j
  rw [hc,betaRadialCoeff_rising _ _ _ _ (Nat.zero_le _)]
  rw [show -(-((H:ℂ)+2)*((R:ℂ)*z)/(p:ℂ))=(((H:ℂ)+2)*(R:ℂ)/(p:ℂ))*z by ring,mul_pow]
  simp only [Nat.zero_add,Nat.one_ascFactorial,Nat.descFactorial_eq_factorial_mul_choose,B]
  push_cast
  ring

def symbolCheck (p b : ℕ) (r c g : ℤ) (v : List ℤ) : Bool :=
  let xs := intervals p b r c (p+1) 0 (.point scale)
  let G := gram v
  decide (G.tail.length≤xs.length ∧ g≤c-G.headD 0-tailCost xs G.tail)

/-- Exact spectral-square test for one count, one denominator interval and every
complex point of the disk. The physical degree is unrestricted within the interval. -/
theorem symbolCheck_sound {p b H : ℕ} (hp : 0<p) {r c g : ℤ} (hr : 0<r)
    (v : List ℤ) (h : symbolCheck p b r c g v = true)
    (hl : (b:ℝ)≤20*((p:ℝ)/((H:ℝ)+2))) (hu : 20*((p:ℝ)/((H:ℝ)+2))≤b+1)
    (w : ℂ) (hw : ‖w‖≤(r:ℝ)/scale) :
    (g:ℝ)/scale ≤ (((((c:ℝ)/scale:ℝ):ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re := by
  let R := (r:ℝ)/scale
  let C := (c:ℝ)/scale
  let t := (p:ℝ)/((H:ℝ)+2)
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hR : 0<R := div_pos (by exact_mod_cast hr) hs
  change (g:ℝ)/scale ≤ (((C:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re
  apply archive_real_disk hR _ _ hw
  · unfold endpointBetaRow
    fun_prop
  intro u hnorm
  let z := u/(R:ℂ)
  have hz : ‖z‖=1 := by dsimp [z]; rw [norm_div,hnorm,Complex.norm_real,Real.norm_of_nonneg hR.le,div_self hR.ne']
  have hsub : u=(R:ℂ)*z := by dsimp [z]; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  have hA : (Ival.point scale).Mem ((scale:ℝ)*coeff p R t 0) := by simp [coeff,Ival.point,Ival.Mem]
  have he := intervals_cover hp r c t hl hu (p+1) 0 hA
  simp only [symbolCheck,decide_eq_true_eq] at h
  have hclear := gram_clearance hz he v c g h.1 h.2
  rw [eval_observed] at hclear
  simp only [Nat.zero_add] at hclear
  have hF := telescope p R C t z (p+1)
  have he0 : coeff p R t (p+1)=0 := by simp [coeff,ratio]
  rw [he0,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero] at hF
  rw [hsub,physical_row hp]
  change (g:ℝ)/scale ≤ (((C:ℂ)-(R:ℂ)*z)*(∑ j∈Finset.range (p+1), (coeff p R t j:ℂ)*z^j)).re
  rw [hF,div_le_iff₀ hs]
  change (g:ℝ) ≤ ((c:ℂ)+z*((scale:ℂ)*∑ j∈Finset.range (p+1),(symCoeff p R C t j:ℂ)*z^j)).re at hclear
  have hid : (c:ℂ)+z*((scale:ℂ)*∑ j∈Finset.range (p+1),(symCoeff p R C t j:ℂ)*z^j) =
      (((C:ℂ)+z*∑ j∈Finset.range (p+1),(symCoeff p R C t j:ℂ)*z^j)*(scale:ℂ)) := by
    have hsC : (scale:ℂ)≠0 := by norm_num [scale]
    dsimp [C]; push_cast; field_simp
  rw [hid,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,mul_zero,sub_zero] at hclear
  exact hclear

/-- Real-part lower bounds in integer units for the five archived count ranges. -/
def marginUnits (p : ℕ) : ℤ :=
  (if p≤3 then 45 else if p≤6 then 39 else if p≤14 then 38 else if p≤39 then 20 else 6)*(scale/100)

structure SymbolRow where
  radiusUnits : ℤ
  centerUnits : ℤ
  factors : Array (List ℤ)
deriving Inhabited

def SymbolRow.good (row : SymbolRow) (p : ℕ) : Bool :=
  decide (scale<row.radiusUnits ∧ scale<row.centerUnits) &&
    (List.range 4).all fun b =>
      symbolCheck p b row.radiusUnits row.centerUnits (marginUnits p) (row.factors[b]?.getD [])

noncomputable def SymbolRow.radius (row : SymbolRow) : ℝ := (row.radiusUnits:ℝ)/scale
noncomputable def SymbolRow.center (row : SymbolRow) : ℝ := (row.centerUnits:ℝ)/scale
noncomputable def margin (p : ℕ) : ℝ := (marginUnits p:ℝ)/scale

theorem SymbolRow.sound {row : SymbolRow} {p H : ℕ} (hp : 0<p) (hB : 5*p≤H+2)
    (h : row.good p = true) (w : ℂ) (hw : ‖w‖≤row.radius) :
    margin p ≤ (((row.center:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  let t := 20*((p:ℝ)/((H:ℝ)+2))
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht4 : t≤4 := by
    have hb : (5:ℝ)*p≤(H:ℝ)+2 := by exact_mod_cast hB
    dsimp [t]; rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  let b := min 3 ⌊t⌋₊
  have hb4 : b<4 := by dsimp [b]; omega
  have hlo : (b:ℝ)≤t := (by exact_mod_cast min_le_right 3 ⌊t⌋₊ : (b:ℝ)≤⌊t⌋₊).trans (Nat.floor_le ht0)
  have hup : t≤(b:ℝ)+1 := by
    rcases le_total 3 ⌊t⌋₊ with h | h
    · rw [show b=3 from min_eq_left h]
      norm_num
      exact ht4
    · rw [show b=⌊t⌋₊ from min_eq_right h]
      exact (Nat.lt_floor_add_one t).le
  exact symbolCheck_sound hp (lt_trans (by decide : 0<scale) h.1.1) _
    (h.2 b (List.mem_range.mpr hb4)) hlo hup w hw

theorem SymbolRow.one_lt_constants {row : SymbolRow} {p : ℕ} (h : row.good p=true) :
    1<row.radius ∧ 1<row.center := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs : (0:ℝ)<scale := by norm_num [scale]
  constructor
  · apply (lt_div_iff₀ hs).mpr; simpa using (by exact_mod_cast h.1.1 : (scale:ℝ)<row.radiusUnits)
  · apply (lt_div_iff₀ hs).mpr; simpa using (by exact_mod_cast h.1.2 : (scale:ℝ)<row.centerUnits)

end Borcea.ArchiveSymbol

