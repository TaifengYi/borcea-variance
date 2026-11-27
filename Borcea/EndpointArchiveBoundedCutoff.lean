import Borcea.EndpointArchiveBoundedPhysical

namespace Borcea.ArchiveSymbol.BoundedWindows

theorem caps {M K y : ℝ} (hy : 0≤y) (hy6 : y≤1/6) (hlo : 23≤K-y)
    (s1 : K-y≤35 → M<12) (s2 : 35≤K-y → K-y≤40 → M<10)
    (s3 : 40≤K-y → K-y≤150 → M<9) (s4 : 150≤K-y → M<10) :
    M≤12 ∧ (35.2≤K → M≤10) ∧ (40.2≤K → K≤150 → M≤9) ∧ (150≤K → M≤10) := by
  have h10 (h : 35≤K-y) : M≤10 := by
    by_cases ha : K-y≤40
    · exact (s2 h ha).le
    by_cases hb : K-y≤150
    · linarith only [s3 (le_of_not_ge ha) hb]
    exact (s4 (le_of_not_ge hb)).le
  refine ⟨?_,fun ht=>h10 (by linarith only [ht,hy6]),?_,fun ht=>h10 (by linarith only [ht,hy6])⟩
  · by_cases h : K-y≤35
    · exact (s1 h).le
    · linarith only [h10 (by linarith)]
  · intro h1 h2
    exact (s3 (by linarith only [h1,hy6]) (by linarith only [h2,hy])).le

end Borcea.ArchiveSymbol.BoundedWindows

namespace Borcea
open ArchiveSymbol ArchiveSymbol.BoundedWindows ExteriorArchiveBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- On the full remaining annulus, checking the finite scalar windows suffices
once the three sharper absolute-drift estimates hold. -/
theorem EndpointViolation.bounded_exterior_of_checks {n : ℕ} (hn : 300≤n)
    {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha6 : 6≤a) (ha13 : a≤13)
    (checks : ∀ s∈sectors,s.checked)
    (disks : ∀ p, 2≤p → p≤390 → Window.Disk p (numericRow p) (floorAt p))
    (sharp :
      let k := ((n:ℝ)-1)/a
      let M := ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum
      (23≤k → k≤35 → M<12) ∧ (35≤k → k≤40 → M<10) ∧ (40≤k → k≤150 → M<9)) : False := by
  let K := (n:ℝ)/a
  let y := 1/a
  let k := ((n:ℝ)-1)/a
  let M := ((rootPoly z).derivative.roots.map (fun q=>(((a:ℂ)-q)⁻¹).re)).sum
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  have ha := V.radius_pos
  by_cases hu : 350≤k
  · obtain ⟨q,hq,hd⟩ := exterior_radial_six_of_sector endpoint_gaussian_sector (by omega : 2≤n) z i ha6 V.mark_eq hu V.total
    exact (V.outside q hq).not_ge hd
  have he : k=K-y := by dsimp [k,K,y]; ring
  have hy0 : 0≤y := by dsimp [y]; positivity
  have hy6 : y≤1/6 := one_div_le_one_div_of_le (by norm_num) ha6
  have hy13 : 1/13≤y := one_div_le_one_div_of_le ha ha13
  have hky : y≤K/300 := by
    dsimp [K,y]; rw [div_le_div_iff₀ ha (by norm_num)]; field_simp; linarith
  have k23 : 23≤k := (le_div_iff₀ ha).mpr (by linarith only [ha13,hN])
  have h23 : 23≤K := by linarith only [k23,he,hy0]
  have hku : K≤351 := by linarith only [hu,he,hy6]
  have h20 : 20*a≤n := (le_div_iff₀ ha).mp (by change (20:ℝ)≤K; linarith only [h23])
  obtain ⟨s1,s2,s3⟩ := sharp
  have hleg := V.exterior_drift_lt_certified_bands hn ha6 (Or.inl (by change (21:ℝ)≤k; linarith only [k23])) (le_of_not_ge hu)
  have s4 := hleg.2.2.2
  change 23≤k → k≤35 → M<12 at s1
  change 35≤k → k≤40 → M<10 at s2
  change 40≤k → k≤150 → M<9 at s3
  change 150≤k → M<10 at s4
  have scap := BoundedWindows.caps hy0 hy6 (he ▸ k23) (he ▸ s1 k23) (he ▸ s2) (he ▸ s3) (he ▸ s4)
  by_cases h0 : K≤26.05
  · refine Sector.exclude (s:=sector0) (checks _ (List.mem_cons_self ..)) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector0.box.contains K y
      change 230000000000 ≤ 10^10*K ∧ 10^10*K ≤ 260500000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 868333334
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((1/1000:ℚ):ℝ)
      push_cast
      apply eps_eight
      have hk' := (div_le_iff₀ ha).mp h0
      linarith only [hk',hN]
    · change M≤12
      exact scap.1
  by_cases h1 : K≤29.1
  · refine Sector.exclude (s:=sector1) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector1.box.contains K y
      change 260500000000 ≤ 10^10*K ∧ 10^10*K ≤ 291000000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 970000000
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((1/1000:ℚ):ℝ)
      push_cast
      apply eps_eight
      have hk' := (div_le_iff₀ ha).mp h1
      linarith only [hk',hN]
    · change M≤12
      exact scap.1
  by_cases h2 : K≤32.15
  · refine Sector.exclude (s:=sector2) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector2.box.contains K y
      change 291000000000 ≤ 10^10*K ∧ 10^10*K ≤ 321500000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1071666667
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((1/1000:ℚ):ℝ)
      push_cast
      apply eps_eight
      have hk' := (div_le_iff₀ ha).mp h2
      linarith only [hk',hN]
    · change M≤12
      exact scap.1
  by_cases h3 : K≤33.675
  · refine Sector.exclude (s:=sector3) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector3.box.contains K y
      change 321500000000 ≤ 10^10*K ∧ 10^10*K ≤ 336750000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1122500000
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((1/1000:ℚ):ℝ)
      push_cast
      apply eps_eight
      have hk' := (div_le_iff₀ ha).mp h3
      linarith only [hk',hN]
    · change M≤12
      exact scap.1
  by_cases h4 : K≤34.4375
  · refine Sector.exclude (s:=sector4) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector4.box.contains K y
      change 336750000000 ≤ 10^10*K ∧ 10^10*K ≤ 344375000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1147916667
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((1/1000:ℚ):ℝ)
      push_cast
      apply eps_eight
      have hk' := (div_le_iff₀ ha).mp h4
      linarith only [hk',hN]
    · change M≤12
      exact scap.1
  by_cases h5 : K≤35.2
  · refine Sector.exclude (s:=sector5) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector5.box.contains K y
      change 344375000000 ≤ 10^10*K ∧ 10^10*K ≤ 352000000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1173333334
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((1/1000:ℚ):ℝ)
      push_cast
      apply eps_eight
      have hk' := (div_le_iff₀ ha).mp h5
      linarith only [hk',hN]
    · change M≤12
      exact scap.1
  by_cases h6 : K≤40.2
  · refine Sector.exclude (s:=sector6) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector6.box.contains K y
      change 352000000000 ≤ 10^10*K ∧ 10^10*K ≤ 402000000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1340000000
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((1/400:ℚ):ℝ)
      push_cast
      apply eps_seven
      have hk' := (div_le_iff₀ ha).mp h6
      linarith only [hk',hN]
    · change M≤10
      exact scap.2.1 (by linarith)
  by_cases h7 : K≤43.63125
  · refine Sector.exclude (s:=sector7) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector7.box.contains K y
      change 402000000000 ≤ 10^10*K ∧ 10^10*K ≤ 436312500000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1454375000
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((17/2500:ℚ):ℝ)
      push_cast
      exact eps_six ha6
    · change M≤9
      exact scap.2.2.1 (by linarith) (by linarith)
  by_cases h8 : K≤47.0625
  · refine Sector.exclude (s:=sector8) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector8.box.contains K y
      change 436312500000 ≤ 10^10*K ∧ 10^10*K ≤ 470625000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1568750000
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((17/2500:ℚ):ℝ)
      push_cast
      exact eps_six ha6
    · change M≤9
      exact scap.2.2.1 (by linarith) (by linarith)
  by_cases h9 : K≤53.925
  · refine Sector.exclude (s:=sector9) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector9.box.contains K y
      change 470625000000 ≤ 10^10*K ∧ 10^10*K ≤ 539250000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1666666667
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((17/2500:ℚ):ℝ)
      push_cast
      exact eps_six ha6
    · change M≤9
      exact scap.2.2.1 (by linarith) (by linarith)
  by_cases h10 : K≤67.65
  · refine Sector.exclude (s:=sector10) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector10.box.contains K y
      change 539250000000 ≤ 10^10*K ∧ 10^10*K ≤ 676500000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1666666667
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((17/2500:ℚ):ℝ)
      push_cast
      exact eps_six ha6
    · change M≤9
      exact scap.2.2.1 (by linarith) (by linarith)
  by_cases h11 : K≤95.1
  · refine Sector.exclude (s:=sector11) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector11.box.contains K y
      change 676500000000 ≤ 10^10*K ∧ 10^10*K ≤ 951000000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1666666667
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((17/2500:ℚ):ℝ)
      push_cast
      exact eps_six ha6
    · change M≤9
      exact scap.2.2.1 (by linarith) (by linarith)
  by_cases h12 : K≤150
  · refine Sector.exclude (s:=sector12) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))))) disks hn V ha6 h20 ?_ ?_ ?_
    · change sector12.box.contains K y
      change 951000000000 ≤ 10^10*K ∧ 10^10*K ≤ 1500000000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1666666667
      norm_num <;> constructor <;> repeat' first | constructor | linarith
    · change Real.exp (1-a)≤((17/2500:ℚ):ℝ)
      push_cast
      exact eps_six ha6
    · change M≤9
      exact scap.2.2.1 (by linarith) (by linarith)
  refine Sector.exclude (s:=sector13) (checks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))))) disks hn V ha6 h20 ?_ ?_ ?_
  · change sector13.box.contains K y
    change 1500000000000 ≤ 10^10*K ∧ 10^10*K ≤ 3510000000000 ∧ 769230769 ≤ 10^10*y ∧ 10^10*y ≤ 1666666667
    norm_num <;> constructor <;> repeat' first | constructor | linarith
  · change Real.exp (1-a)≤((17/2500:ℚ):ℝ)
    push_cast
    exact eps_six ha6
  · change M≤10
    exact scap.2.2.2 (by linarith)

end Borcea


