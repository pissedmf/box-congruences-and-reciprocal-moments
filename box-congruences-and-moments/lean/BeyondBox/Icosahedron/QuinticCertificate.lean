module

public import BeyondBox.Icosahedron.Quintic
public import BeyondBox.Icosahedron.Remainder

/-!
# Quintic subresultant certificate
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

open Certificate

namespace fCertificate

variable {K : Type*} [CommRing K] (u v : K)

def p0 : K[X] :=
  vec5 1 u (-6 * u - 10) v (-u ^ 2 + 12 * u - 3 * v + 25) (u ^ 3 + 24 * u ^ 2 + 27 * u + 9 * v -
    24)

def p1 : K[X] :=
  vec4 5 (4 * u) (-18 * u - 30) (2 * v) (-u ^ 2 + 12 * u - 3 * v + 25)

def b2 : K :=
  -4 * u ^ 2 - 60 * u - 100

def c2 : K :=
  18 * u ^ 2 + 30 * u + 15 * v

def p2 : K[X] :=
  vec3 (b2 u) (c2 u v) (-20 * u ^ 2 - 2 * u * v + 240 * u - 60 * v + 500) (26 * u ^ 3 + 588 *
    u ^ 2 + 3 * u * v + 650 * u + 225 * v - 600)

def b3 : K :=
  -124 * u ^ 4 + 8 * u ^ 3 * v - 3000 * u ^ 3 + 180 * u ^ 2 * v - 10380 * u ^ 2 - 340 * u * v -
    10800 * u + 45 * v ^ 2 - 1200 * v - 2000

def c3 : K :=
  8 * u ^ 5 + 672 * u ^ 4 - 24 * u ^ 3 * v + 11144 * u ^ 3 - 328 * u ^ 2 * v + 30960 * u ^ 2 - 6
    * u * v ^ 2 + 3120 * u * v + 16800 * u - 180 * v ^ 2 + 6800 * v - 12000

def p3 : K[X] :=
  vec2 (b3 u v) (c3 u v) (16 * u ^ 6 + 708 * u ^ 5 + 8820 * u ^ 4 + 204 * u ^ 3 * v + 23244 * u
    ^ 3 + 4272 * u ^ 2 * v + 16140 * u ^ 2 + 9 * u * v ^ 2 + 5460 * u * v + 3600 * u + 675 * v ^
    2 - 3000 * v + 10000)

def b4 : K :=
  -2 * (16 * u - v + 30) * F u v

def c4 : K :=
  -(2 * u ^ 2 - 18 * u + 3 * v - 40) * F u v

def p4 : K[X] :=
  vec1 (b4 u v) (c4 u v)

set_option maxHeartbeats 6000000 in
private theorem step1 :
    C (5 ^ 2) * (p0 u v) = C (1 ^ 2) * (p2 u v) +
      (p1 u v) * (C (1 * 5) * X +
        C ((u) * 5 - 1 * (4 * u))) := by
  unfold p0 vec5 p1 vec4 p2 vec3 b2 c2
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

set_option maxHeartbeats 6000000 in
private theorem step2 :
    C ((b2 u) ^ 2) * (p1 u v) = C (5 ^ 2) * (p3 u v) +
      (p2 u v) * (C (5 * (b2 u)) * X +
        C ((4 * u) * (b2 u) - 5 * (c2 u v))) := by
  unfold p1 vec4 p2 vec3 b2 c2 p3 vec2 b3 c3
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 6000000 in
private theorem step3 :
    C ((b3 u v) ^ 2) * (p2 u v) = C ((b2 u) ^ 2) * (p4 u v) +
      (p3 u v) * (C ((b2 u) * (b3 u v)) * X +
        C ((c2 u v) * (b3 u v) - (b2 u) * (c3 u v))) := by
  unfold p2 vec3 b2 c2 p3 vec2 b3 c3 p4 vec1 b4 c4 F F₀ F₁ F₂
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 6000000 in
private theorem step4 :
    C ((b4 u v) ^ 2) * (p3 u v) = C ((b3 u v) ^ 2) * (C (F u v ^ 2)) +
      (p4 u v) * (C ((b3 u v) * (b4 u v)) * X +
        C ((c3 u v) * (b4 u v) - (b3 u v) * (c4 u v))) := by
  unfold p3 vec2 b3 c3 p4 vec1 b4 c4
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 1100000 in
theorem certificate [IsDomain K] (η : K →+* ℤ) (hu : η u = 0) (hv : η v = 0) :
    (p0 u v).resultant (p1 u v) 5 4 = F u v ^ 2 := by
  have h := subresultant_end (p4 u v) (b4 u v) (F u v ^ 2)
  have h4 : ((b4 u v) : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [b4, F, F₀, F₁, F₂, hu, hv, map_ofNat] at ee
  have h := subresultant_step 0 (p3 u v) (p4 u v) (C (F u v ^ 2))
    (b3 u v) (b4 u v) _ _ (F u v ^ 2)
    (vec1_deg _ _) (natDegree_C _).le (vec1_lead _ _) h4 (step4 u v) h
  have h3 : ((b3 u v) : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [b3, hu, hv, map_ofNat] at ee
  have h := subresultant_step 1 (p2 u v) (p3 u v) (p4 u v)
    (b2 u) (b3 u v) _ _ (F u v ^ 2)
    (vec2_deg _ _ _) (vec1_deg _ _) (vec2_lead _ _ _) h3 (step3 u v) h
  have h2 : ((b2 u) : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [b2, hu, map_ofNat] at ee
  have h := subresultant_step 2 (p1 u v) (p2 u v) (p3 u v)
    5 (b2 u) _ _ (F u v ^ 2)
    (vec3_deg _ _ _ _) (vec2_deg _ _ _) (vec3_lead _ _ _ _) h2 (step2 u v) h
  have h1 : (5 : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [map_ofNat] at ee
  have h := subresultant_step 3 (p0 u v) (p1 u v) (p2 u v)
    1 5 _ _ (F u v ^ 2)
    (vec4_deg _ _ _ _ _) (vec3_deg _ _ _ _) (vec4_lead _ _ _ _ _) h1 (step1 u v) h
  simpa only [one_pow, one_mul] using h

end fCertificate

end BeyondBox.Icosahedron
