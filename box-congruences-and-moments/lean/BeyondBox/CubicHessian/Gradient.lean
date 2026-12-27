module

public import BeyondBox.CubicFourier.Orthogonality
public import BeyondBox.SquareAlgebra.Lift

/-!
# Implicit gradient and symmetric Hessian on a cubic sheet
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open SquareAlgebra

section Partial
variable {K : Type*} [CommRing K]

def Rd (d u v : K) : K :=
  32*d*u^7 + 2520*d^2*u^6 + 54496*d^3*u^5 + 341400*d^4*u^4 + 546192*d^5*u^3 - 383040*d^6*u^2 -
    876800*d^7*u + 216000*d^8 + 664*d*u^4*v + 27720*d^2*u^3*v + 177136*d^3*u^2*v + 181200*d^4*u*v -
    170400*d^5*v - 90*u^2*v^2 + 2772*d*u*v^2 + 19440*d^2*v^2

def Ru (d u v : K) : K :=
  112*d^2*u^6 + 5040*d^3*u^5 + 68120*d^4*u^4 + 273120*d^5*u^3 + 273096*d^6*u^2 - 109440*d^7*u -
    109600*d^8 + 1328*d^2*u^3*v + 27720*d^3*u^2*v + 88568*d^4*u*v + 36240*d^5*v - 12*u^2*v^2 -
    180*d*u*v^2 + 1386*d^2*v^2

def Rdd (d u v : K) : K :=
  32*u^7 + 5040*d*u^6 + 163488*d^2*u^5 + 1365600*d^3*u^4 + 2730960*d^4*u^3 - 2298240*d^5*u^2 -
    6137600*d^6*u + 1728000*d^7 + 664*u^4*v + 55440*d*u^3*v + 531408*d^2*u^2*v + 724800*d^3*u*v -
    852000*d^4*v + 2772*u*v^2 + 38880*d*v^2

def Rdu (d u v : K) : K :=
  224*d*u^6 + 15120*d^2*u^5 + 272480*d^3*u^4 + 1365600*d^4*u^3 + 1638576*d^5*u^2 - 766080*d^6*u -
    876800*d^7 + 2656*d*u^3*v + 83160*d^2*u^2*v + 354272*d^3*u*v + 181200*d^4*v - 180*u*v^2 +
    2772*d*v^2

def Ruu (d u v : K) : K :=
  672*d^2*u^5 + 25200*d^3*u^4 + 272480*d^4*u^3 + 819360*d^5*u^2 + 546192*d^6*u - 109440*d^7 +
    3984*d^2*u^2*v + 55440*d^3*u*v + 88568*d^4*v - 24*u*v^2 - 180*d*v^2

def Rdv (d u v : K) : K :=
  664*d*u^4 + 27720*d^2*u^3 + 177136*d^3*u^2 + 181200*d^4*u - 170400*d^5 - 180*u^2*v + 5544*d*u*v +
    38880*d^2*v

def Ruv (d u v : K) : K :=
  1328*d^2*u^3 + 27720*d^3*u^2 + 88568*d^4*u + 36240*d^5 - 24*u^2*v - 360*d*u*v + 2772*d^2*v

def Rvv (d u v : K) : K :=
  -8*u^3 - 180*d*u^2 + 2772*d^2*u + 12960*d^3 - 162*v

def det (h : K × K × K) : K := h.1*h.2.2 - h.2.1^2

end Partial

variable {K : Type*} [Field K]

def gradient (d u v : K) : K × K :=
  (-Rd d u v / Rv d u v, -Ru d u v / Rv d u v)

/-- Implicit second derivative. Arguments a,b,c,w are the ij, iv, jv,
vv partials, r,s are the two first derivatives and h is the v partial. -/
def entry (a b c w r s h : K) : K := -(a + b*s + c*r + w*r*s) / h

def hessian (d u v : K) : K × K × K :=
  let g := gradient d u v
  let e := fun a b c r s => entry a b c (Rvv d u v) r s (Rv d u v)
  (e (Rdd d u v) (Rdv d u v) (Rdv d u v) g.1 g.1,
   e (Rdu d u v) (Rdv d u v) (Ruv d u v) g.1 g.2,
   e (Ruu d u v) (Ruv d u v) (Ruv d u v) g.2 g.2)

def signedHessian (d u : K) (b : Fin 4 → K × K) (v : Fin 4 → K) : K × K × K :=
  let h := fun i => hessian (d+(b i).1) (u+(b i).2) (v i)
  h 0 - h 1 - h 2 + h 3

end BeyondBox.CubicHessian
