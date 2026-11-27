import Borcea.EndpointWideSectorFormData
import Borcea.EndpointSectorCover

namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial

def unitWeight (right : Bool) : Pair := if right then add (realE h) zvar else weight
def unitForm (right : Bool) : Expr := .sub (sqnorm (mul (unitWeight right) P))
  (.mul (.C (1035000000^2)) (.pow (sqnorm base) 18))

def linear (i j k : ℤ) : Expr :=
  .add (.add (.mul (.C i) .T) (.mul (.C j) .X)) (.mul (.C k) .Y)

def unitTriangle (right : Bool) (p q r s u v : ℤ) : Expr :=
  (unitForm right).subst (linear 40 40 40)
    (linear (20*p+11*q) (20*r+11*s) (20*u+11*v)) (linear (20*q) (20*s) (20*v))

end Borcea.EndpointWideGaussian
