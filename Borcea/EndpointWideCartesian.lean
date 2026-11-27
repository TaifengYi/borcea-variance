import Mathlib.Tactic

namespace Borcea.EndpointWideGaussian

theorem cartesianPower1 (z : ℂ) : z^1 = ⟨z.re, z.im⟩ := by
  simp

theorem cartesianPower2 (z : ℂ) : z^2 = ⟨z.re^2+(-1)*z.im^2, 2*z.re*z.im⟩ := by
  rw [show z^2=z^1*z by ring, cartesianPower1]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower3 (z : ℂ) : z^3 = ⟨z.re^3+(-3)*z.re*z.im^2, 3*z.re^2*z.im+(-1)*z.im^3⟩ := by
  rw [show z^3=z^2*z by ring, cartesianPower2]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower4 (z : ℂ) : z^4 = ⟨z.re^4+(-6)*z.re^2*z.im^2+z.im^4, 4*z.re^3*z.im+(-4)*z.re*z.im^3⟩ := by
  rw [show z^4=z^3*z by ring, cartesianPower3]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower5 (z : ℂ) : z^5 = ⟨z.re^5+(-10)*z.re^3*z.im^2+5*z.re*z.im^4, 5*z.re^4*z.im+(-10)*z.re^2*z.im^3+z.im^5⟩ := by
  rw [show z^5=z^4*z by ring, cartesianPower4]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower6 (z : ℂ) : z^6 = ⟨z.re^6+(-15)*z.re^4*z.im^2+15*z.re^2*z.im^4+(-1)*z.im^6, 6*z.re^5*z.im+(-20)*z.re^3*z.im^3+6*z.re*z.im^5⟩ := by
  rw [show z^6=z^5*z by ring, cartesianPower5]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower7 (z : ℂ) : z^7 = ⟨z.re^7+(-21)*z.re^5*z.im^2+35*z.re^3*z.im^4+(-7)*z.re*z.im^6, 7*z.re^6*z.im+(-35)*z.re^4*z.im^3+21*z.re^2*z.im^5+(-1)*z.im^7⟩ := by
  rw [show z^7=z^6*z by ring, cartesianPower6]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower8 (z : ℂ) : z^8 = ⟨z.re^8+(-28)*z.re^6*z.im^2+70*z.re^4*z.im^4+(-28)*z.re^2*z.im^6+z.im^8, 8*z.re^7*z.im+(-56)*z.re^5*z.im^3+56*z.re^3*z.im^5+(-8)*z.re*z.im^7⟩ := by
  rw [show z^8=z^7*z by ring, cartesianPower7]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower9 (z : ℂ) : z^9 = ⟨z.re^9+(-36)*z.re^7*z.im^2+126*z.re^5*z.im^4+(-84)*z.re^3*z.im^6+9*z.re*z.im^8, 9*z.re^8*z.im+(-84)*z.re^6*z.im^3+126*z.re^4*z.im^5+(-36)*z.re^2*z.im^7+z.im^9⟩ := by
  rw [show z^9=z^8*z by ring, cartesianPower8]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower10 (z : ℂ) : z^10 = ⟨z.re^10+(-45)*z.re^8*z.im^2+210*z.re^6*z.im^4+(-210)*z.re^4*z.im^6+45*z.re^2*z.im^8+(-1)*z.im^10, 10*z.re^9*z.im+(-120)*z.re^7*z.im^3+252*z.re^5*z.im^5+(-120)*z.re^3*z.im^7+10*z.re*z.im^9⟩ := by
  rw [show z^10=z^9*z by ring, cartesianPower9]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower11 (z : ℂ) : z^11 = ⟨z.re^11+(-55)*z.re^9*z.im^2+330*z.re^7*z.im^4+(-462)*z.re^5*z.im^6+165*z.re^3*z.im^8+(-11)*z.re*z.im^10, 11*z.re^10*z.im+(-165)*z.re^8*z.im^3+462*z.re^6*z.im^5+(-330)*z.re^4*z.im^7+55*z.re^2*z.im^9+(-1)*z.im^11⟩ := by
  rw [show z^11=z^10*z by ring, cartesianPower10]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower12 (z : ℂ) : z^12 = ⟨z.re^12+(-66)*z.re^10*z.im^2+495*z.re^8*z.im^4+(-924)*z.re^6*z.im^6+495*z.re^4*z.im^8+(-66)*z.re^2*z.im^10+z.im^12, 12*z.re^11*z.im+(-220)*z.re^9*z.im^3+792*z.re^7*z.im^5+(-792)*z.re^5*z.im^7+220*z.re^3*z.im^9+(-12)*z.re*z.im^11⟩ := by
  rw [show z^12=z^11*z by ring, cartesianPower11]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower13 (z : ℂ) : z^13 = ⟨z.re^13+(-78)*z.re^11*z.im^2+715*z.re^9*z.im^4+(-1716)*z.re^7*z.im^6+1287*z.re^5*z.im^8+(-286)*z.re^3*z.im^10+13*z.re*z.im^12, 13*z.re^12*z.im+(-286)*z.re^10*z.im^3+1287*z.re^8*z.im^5+(-1716)*z.re^6*z.im^7+715*z.re^4*z.im^9+(-78)*z.re^2*z.im^11+z.im^13⟩ := by
  rw [show z^13=z^12*z by ring, cartesianPower12]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower14 (z : ℂ) : z^14 = ⟨z.re^14+(-91)*z.re^12*z.im^2+1001*z.re^10*z.im^4+(-3003)*z.re^8*z.im^6+3003*z.re^6*z.im^8+(-1001)*z.re^4*z.im^10+91*z.re^2*z.im^12+(-1)*z.im^14, 14*z.re^13*z.im+(-364)*z.re^11*z.im^3+2002*z.re^9*z.im^5+(-3432)*z.re^7*z.im^7+2002*z.re^5*z.im^9+(-364)*z.re^3*z.im^11+14*z.re*z.im^13⟩ := by
  rw [show z^14=z^13*z by ring, cartesianPower13]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower15 (z : ℂ) : z^15 = ⟨z.re^15+(-105)*z.re^13*z.im^2+1365*z.re^11*z.im^4+(-5005)*z.re^9*z.im^6+6435*z.re^7*z.im^8+(-3003)*z.re^5*z.im^10+455*z.re^3*z.im^12+(-15)*z.re*z.im^14, 15*z.re^14*z.im+(-455)*z.re^12*z.im^3+3003*z.re^10*z.im^5+(-6435)*z.re^8*z.im^7+5005*z.re^6*z.im^9+(-1365)*z.re^4*z.im^11+105*z.re^2*z.im^13+(-1)*z.im^15⟩ := by
  rw [show z^15=z^14*z by ring, cartesianPower14]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower16 (z : ℂ) : z^16 = ⟨z.re^16+(-120)*z.re^14*z.im^2+1820*z.re^12*z.im^4+(-8008)*z.re^10*z.im^6+12870*z.re^8*z.im^8+(-8008)*z.re^6*z.im^10+1820*z.re^4*z.im^12+(-120)*z.re^2*z.im^14+z.im^16, 16*z.re^15*z.im+(-560)*z.re^13*z.im^3+4368*z.re^11*z.im^5+(-11440)*z.re^9*z.im^7+11440*z.re^7*z.im^9+(-4368)*z.re^5*z.im^11+560*z.re^3*z.im^13+(-16)*z.re*z.im^15⟩ := by
  rw [show z^16=z^15*z by ring, cartesianPower15]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower17 (z : ℂ) : z^17 = ⟨z.re^17+(-136)*z.re^15*z.im^2+2380*z.re^13*z.im^4+(-12376)*z.re^11*z.im^6+24310*z.re^9*z.im^8+(-19448)*z.re^7*z.im^10+6188*z.re^5*z.im^12+(-680)*z.re^3*z.im^14+17*z.re*z.im^16, 17*z.re^16*z.im+(-680)*z.re^14*z.im^3+6188*z.re^12*z.im^5+(-19448)*z.re^10*z.im^7+24310*z.re^8*z.im^9+(-12376)*z.re^6*z.im^11+2380*z.re^4*z.im^13+(-136)*z.re^2*z.im^15+z.im^17⟩ := by
  rw [show z^17=z^16*z by ring, cartesianPower16]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

theorem cartesianPower18 (z : ℂ) : z^18 = ⟨z.re^18+(-153)*z.re^16*z.im^2+3060*z.re^14*z.im^4+(-18564)*z.re^12*z.im^6+43758*z.re^10*z.im^8+(-43758)*z.re^8*z.im^10+18564*z.re^6*z.im^12+(-3060)*z.re^4*z.im^14+153*z.re^2*z.im^16+(-1)*z.im^18, 18*z.re^17*z.im+(-816)*z.re^15*z.im^3+8568*z.re^13*z.im^5+(-31824)*z.re^11*z.im^7+48620*z.re^9*z.im^9+(-31824)*z.re^7*z.im^11+8568*z.re^5*z.im^13+(-816)*z.re^3*z.im^15+18*z.re*z.im^17⟩ := by
  rw [show z^18=z^17*z by ring, cartesianPower17]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring

end Borcea.EndpointWideGaussian
