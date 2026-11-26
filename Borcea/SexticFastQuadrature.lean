import Borcea.SexticMovingPanel
import Borcea.LowDegreeQuadrature

namespace Borcea.LowDegreeCover.SexticQuadrature
open BorceaVariance Certificate ProjectedQuadrature MeasureTheory FiniteExclusions FiniteCells

def side (s H A K ah l u : ℚ) (before : Bool) : ℚ :=
  let cs := curves H A K ah
  min (min (5*cb 5 s*cs.beta.integral l u) (5*cl 5 s*cs.linear.integral l u))
    (min (5*s*(cs.retainedBeta before).integral l u) (5*s*(cs.retainedLinear before).integral l u))

theorem side_sound (q : Fin 5 → ℂ) (hq : ∀j, ‖q j‖≤1) (a : ℝ) (ha : 0≤a)
    {s H A K ah l u : ℚ} (hupp : a≤(ah:ℝ)) (hs : secondMoment q≤(s:ℝ))
    (hA : (A:ℝ)≤a^2*secondMoment q) (hH : (H:ℝ)≤2*a*(mean q).re-a^2*secondMoment q)
    (hK : factorMean q a 1≤(K:ℝ)) (hl : 0≤l) (hlu : l≤u) (hu : u≤1)
    (before : Bool) (hd : ∀t∈Set.Icc (l:ℝ) (u:ℝ),
       max 0 (1-(ah:ℝ)*t)=if before then 1-(ah:ℝ)*t else 0) :
    (∫t in (l:ℝ)..(u:ℝ), t*directMajorant q a t)≤(side s H A K ah l u before:ℝ) := by
  have sub {t : ℝ} (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) : t∈Set.Icc (0:ℝ) 1 :=
    ⟨(by exact_mod_cast hl : 0≤(l:ℝ)).trans ht.1,ht.2.trans (by exact_mod_cast hu)⟩
  have point (t : ℝ) (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) := profiles (by decide : 0<5) q a hA hH hK (sub ht)
  have db (t : ℝ) (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) :=
    direct_pointwise (by decide : 2≤5) q hq a t hs (point t ht).1 (point t ht).2
  have dr (t : ℝ) (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) :=
    retained_at hq ha hupp (sub ht).1 hs (point t ht).1 (point t ht).2 before (hd t ht)
  unfold side
  push_cast only [Rat.cast_min]
  refine le_min (le_min (integral_bound q a _ hl hlu ?_) (integral_bound q a _ hl hlu ?_))
    (le_min (integral_bound q a _ hl hlu ?_) (integral_bound q a _ hl hlu ?_))
  · intro t ht
    rw [(curves_values H A K ah t).1]
    simpa only [Nat.reduceSub,Nat.cast_ofNat,show (4:ℝ)/2=2 by norm_num,Real.rpow_two,
      Rat.cast_mul,Rat.cast_ofNat] using (db t ht).1
  · intro t ht
    rw [(curves_values H A K ah t).2.1,← pow_mul]
    simpa only [Nat.reduceSub,Nat.cast_ofNat,Rat.cast_mul,Rat.cast_ofNat] using (db t ht).2
  · intro t ht
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using (dr t ht).1
  · intro t ht
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using (dr t ht).2

def panel (s H A K ah l u : ℚ) : ℚ :=
  if 1≤ah*l then side s H A K ah l u false
  else if ah*u≤1 then side s H A K ah l u true
  else side s H A K ah l (1/ah) true+side s H A K ah (1/ah) u false

theorem panel_sound (q : Fin 5 → ℂ) (hq : ∀j, ‖q j‖≤1) (a : ℝ) (ha : 0≤a)
    {s H A K ah l u : ℚ} (hupp : a≤(ah:ℝ)) (hs : secondMoment q≤(s:ℝ))
    (hA : (A:ℝ)≤a^2*secondMoment q) (hH : (H:ℝ)≤2*a*(mean q).re-a^2*secondMoment q)
    (hK : factorMean q a 1≤(K:ℝ)) (hl : 0≤l) (hlu : l≤u) (hu : u≤1) :
    (∫t in (l:ℝ)..(u:ℝ), t*directMajorant q a t)≤(panel s H A K ah l u:ℝ) := by
  have hposR := ha.trans hupp
  have hnon : 0≤ah := by exact_mod_cast hposR
  have pre {v w : ℚ} (hv : 0≤v) (hvw : v≤w) (hw : w≤1) (hw' : ah*w≤1) :=
    side_sound q hq a ha hupp hs hA hH hK hv hvw hw true (fun t ht =>
      max_eq_right (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 hposR).trans (by exact_mod_cast hw'))))
  have post {v w : ℚ} (hv : 0≤v) (hvw : v≤w) (hw : w≤1) (hv' : 1≤ah*v) :=
    side_sound q hq a ha hupp hs hA hH hK hv hvw hw false (fun t ht =>
      max_eq_left (sub_nonpos.mpr ((by exact_mod_cast hv' : 1≤(ah:ℝ)*(v:ℝ)).trans
        (mul_le_mul_of_nonneg_left ht.1 hposR))))
  unfold panel
  split_ifs with hp hr
  · exact post hl hlu hu hp
  · exact pre hl hlu hu hr
  · have hpos : 0<ah := lt_of_le_of_ne hnon (by rintro rfl; simp at hr)

    have hid : ah*(1/ah)=1 := mul_one_div_cancel hpos.ne'
    have lo : l≤1/ah := (le_div_iff₀ hpos).2 (by linarith [mul_comm ah l])
    have hi : 1/ah≤u := (div_le_iff₀ hpos).2 (by linarith [mul_comm ah u])
    have cont : Continuous (fun x : ℝ => x*directMajorant q a x) := by unfold directMajorant; fun_prop
    rw [Rat.cast_add,← intervalIntegral.integral_add_adjacent_intervals (b:=((1/ah:ℚ):ℝ))
      (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)]
    exact add_le_add (pre hl lo (hi.trans hu) hid.le) (post (hl.trans lo) hi hu hid.ge)

def fastRemainder (N : ℕ) (b : FiniteExclusions.Box) (V H : ℚ) : ℚ :=
  ∑ j∈Finset.range N, panel b.sh H (b.al^2*b.sl) (kappa V H b.sh) b.ah (grid N j) (grid N (j+1))

def fastScore (N : ℕ) (b : FiniteExclusions.Box) (M V H : ℚ) : ℚ :=
  (kappa V H b.sh)^5+5/6*(M*b.rh*(upperRoot b.sh)^5)+b.ah^2*fastRemainder N b V H

def fastRejects (N : ℕ) (b : FiniteExclusions.Box) (M V H : ℚ) : Bool :=
  decide (0≤b.sl ∧ 0≤b.al ∧ 0<N ∧ fastScore N b M V H<1)

theorem fast_sound (w : Configuration 5) (c : Cell) (hw : w.inCell c)
    {V H : ℚ} (hV : secondMoment w.critical≤(V:ℝ))
    (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q) (N : ℕ) :
    fastRejects N c.box c.m.hi V H = false := by
  rw [fastRejects,decide_eq_false_iff_not]
  rintro ⟨hsl,hal,hN,accept⟩
  obtain ⟨la,ua,_,_,ls,us⟩ := Cell.box_contains hw
  have hk := kappa_sound (by decide : 0<5) w hV us hH
  have hA := mul_le_mul (pow_le_pow_left₀ (by exact_mod_cast hal : 0≤(c.box.al:ℝ)) la 2)
    ls (by exact_mod_cast hsl : 0≤(c.box.sl:ℝ)) (sq_nonneg w.a)
  have hunit j : ‖w.q j‖≤1 := (reciprocal_norm_lt_one w.a w.critical w.far j).le
  have gridOK := grid_sound hN
  have hp := meshCheck_sound gridOK
  have integral : (∫t in (0:ℝ)..1, t*directMajorant w.q w.a t)≤(fastRemainder N c.box V H:ℝ) := by
    apply sum_segment_upper_bounds gridOK (by unfold directMajorant; fun_prop)
    intro j hj
    exact panel_sound w.q hunit w.a w.nonneg ua us (by exact_mod_cast hA) hH hk
      (hp.2.2.1 j (by omega)).1 (hp.2.2.2 j hj) (hp.2.2.1 (j+1) (by omega)).2
  have h := necessary (by decide : 0<5) w c hw hk integral
  have hh : 1≤(fastScore N c.box c.m.hi V H:ℝ) := by
    simpa only [fastScore,Nat.cast_ofNat,show (5:ℚ)+1=6 by norm_num] using h
  exact (not_lt_of_ge hh) (by exact_mod_cast accept)

end Borcea.LowDegreeCover.SexticQuadrature
