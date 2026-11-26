import Borcea.CentroidSignedBounds
import Borcea.CentroidSigned180
import Borcea.CentroidSigned196
import Borcea.CentroidSigned221
import Borcea.CentroidSigned251

namespace Borcea
open FiniteExclusions FiniteExclusions.SignedCover

/-- Four signed-centroid registers cover all marked roots in degrees
180 through 290 at seventeen tenths and every larger exponent. -/
theorem degreeBound_seventeenTenths_180_to_290 {n : ℕ} (hn : 180≤n) (hN : n≤290)
    {p : ℝ} (hp : 17/10≤p) : DegreeBound n p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have band (t : CentroidCover.Band) (tree : FiniteCells.Tree)
      (accepted : SignedCover.accepts 1 t tree ⟨⟨0,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true)
      (x : ℚ) (hL : 2≤t.lo) (hl : t.lo≤m) (hh : m≤t.hi)
      (hV : 0≤t.variance) (hv : ((t.hi:ℚ)+1)^3≤t.variance^17)
      (hx : 0≤x) (hnum : 128*(1+x)^4≤((t.lo+1:ℕ):ℚ))
      (hc : t.logLower≤7*(69314718/100000000)+8*x/(2+x)) : DegreeBound (m+1) p := by
    apply degreeBound_of_signed_band t tree accepted (by omega) hL hl hh hV hv _ hp
    have h := logLower_fourth hx hnum hc
    apply h.trans (Real.log_le_log (by positivity) _)
    exact_mod_cast Nat.add_le_add_right hl 1
  by_cases b : m≤194
  · exact band degrees180to195 _ degrees180to195_accepted (889/10000) (by decide +kernel)
      (by change 179≤m; omega) b (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases d : m≤219
  · exact band degrees196to220 _ degrees196to220_accepted (1124/10000) (by decide +kernel)
      (by change 195≤m; omega) d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases f : m≤249
  · exact band degrees221to250 _ degrees221to250_accepted (1462/10000) (by decide +kernel)
      (by change 220≤m; omega) f (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact band degrees251to290 _ degrees251to290_accepted (1833/10000) (by decide +kernel)
    (by change 250≤m; omega) (by change m≤289; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea
