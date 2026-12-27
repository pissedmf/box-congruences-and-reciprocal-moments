module

public import BeyondBox.Icosahedron.Quintic
public import BeyondBox.Icosahedron.Remainder

/-!
# Critical sextic subresultant certificate
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

open Certificate

namespace WCertificate

variable {K : Type*} [CommRing K] (u : K)

def p0 : K[X] :=
  vec6 3 (2 * u - 12) (35 - 15 * u) (72 * u + 60) (u ^ 2 - 174 * u - 295) (-2 * u ^ 3 - 48 * u ^
    2 - 54 * u + 48) (3 * u ^ 3 + 63 * u ^ 2 + 189 * u + 153)

def p1 : K[X] :=
  vec5 18 (10 * u - 60) (140 - 60 * u) (216 * u + 180) (2 * u ^ 2 - 348 * u - 590) (-2 * u ^ 3 -
    48 * u ^ 2 - 54 * u + 48)

def b2 : K :=
  -60 * u ^ 2 - 900 * u + 1620

def c2 : K :=
  360 * u ^ 2 + 8664 * u + 14760

def p2 : K[X] :=
  vec4 (b2 u) (c2 u) (-1080 * u ^ 2 - 30888 * u - 57240) (-552 * u ^ 3 - 10800 * u ^ 2 - 23568 *
    u - 8280) (12 * u ^ 4 + 1188 * u ^ 3 + 19008 * u ^ 2 + 59004 * u + 51300)

def b3 : K :=
  7200 * u ^ 4 + 216000 * u ^ 3 + 2405472 * u ^ 2 + 11782080 * u + 22816800

def c3 : K :=
  -1440 * u ^ 5 - 86400 * u ^ 4 - 1622880 * u ^ 3 - 13319424 * u ^ 2 - 47907360 * u - 61905600

def p3 : K[X] :=
  vec3 (b3 u) (c3 u) (-960 * u ^ 6 - 38880 * u ^ 5 - 582816 * u ^ 4 - 4191840 * u ^ 3 - 15199584
    * u ^ 2 - 28841760 * u - 18669600) (1440 * u ^ 6 + 61536 * u ^ 5 + 1043424 * u ^ 4 + 8949024
    * u ^ 3 + 38974752 * u ^ 2 + 78792480 * u + 57844800)

def b4 : K :=
  -768 * A₀ u * (195 * u ^ 6 + 8775 * u ^ 5 + 166634 * u ^ 4 + 1708395 * u ^ 3 + 9952730 * u ^ 2
    + 31135575 * u + 40738875)

def c4 : K :=
  -4608 * A₀ u * (5 * u ^ 7 + 165 * u ^ 6 + 1818 * u ^ 5 + 1733 * u ^ 4 - 129862 * u ^ 3 -
    1170535 * u ^ 2 - 4221375 * u - 5659500)

def p4 : K[X] :=
  vec2 (b4 u) (c4 u) (2304 * A₀ u * (15 * u ^ 7 + 716 * u ^ 6 + 15399 * u ^ 5 + 187797 * u ^ 4 +
    1358979 * u ^ 3 + 5659905 * u ^ 2 + 12105900 * u + 9428625))

def b5 : K :=
  -49152 * A₀ u ^ 3 * B₀ u * (5 * u ^ 6 + 225 * u ^ 5 + 4272 * u ^ 4 + 43785 * u ^ 3 + 254868 *
    u ^ 2 + 795645 * u + 1035575)

def c5 : K :=
  24576 * A₀ u ^ 3 * B₀ u * (15 * u ^ 6 + 623 * u ^ 5 + 10866 * u ^ 4 + 101195 * u ^ 3 + 524754
    * u ^ 2 + 1413135 * u + 1506975)

def p5 : K[X] :=
  vec1 (b5 u) (c5 u)

set_option maxHeartbeats 6000000 in
private theorem step1 :
    C (18 ^ 2) * (p0 u) = C (1 ^ 2) * (p2 u) +
      (p1 u) * (C (3 * 18) * X +
        C ((2 * u - 12) * 18 - 3 * (10 * u - 60))) := by
  unfold p0 vec6 p1 vec5 p2 vec4 b2 c2
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

set_option maxHeartbeats 6000000 in
private theorem step2 :
    C ((b2 u) ^ 2) * (p1 u) = C (18 ^ 2) * (p3 u) +
      (p2 u) * (C (18 * (b2 u)) * X +
        C ((10 * u - 60) * (b2 u) - 18 * (c2 u))) := by
  unfold p1 vec5 p2 vec4 b2 c2 p3 vec3 b3 c3
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 6000000 in
private theorem step3 :
    C ((b3 u) ^ 2) * (p2 u) = C ((b2 u) ^ 2) * (p4 u) +
      (p3 u) * (C ((b2 u) * (b3 u)) * X +
        C ((c2 u) * (b3 u) - (b2 u) * (c3 u))) := by
  unfold p2 vec4 b2 c2 p3 vec3 b3 c3 p4 vec2 b4 c4 A₀
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 6000000 in
private theorem step4 :
    C ((b4 u) ^ 2) * (p3 u) = C ((b3 u) ^ 2) * (p5 u) +
      (p4 u) * (C ((b3 u) * (b4 u)) * X +
        C ((c3 u) * (b4 u) - (b3 u) * (c4 u))) := by
  unfold p3 vec3 b3 c3 p4 vec2 b4 c4 p5 vec1 b5 c5 A₀ B₀
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 6000000 in
private theorem step5 :
    C ((b5 u) ^ 2) * (p4 u) = C ((b4 u) ^ 2) * (C (786432 * A₀ u ^ 6 * B₀ u ^ 4)) +
      (p5 u) * (C ((b4 u) * (b5 u)) * X +
        C ((c4 u) * (b5 u) - (b4 u) * (c5 u))) := by
  unfold p4 vec2 b4 c4 p5 vec1 b5 c5 A₀ B₀
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 1100000 in
theorem certificate [IsDomain K] (η : K →+* ℤ) (hu : η u = 0) :
    (p0 u).resultant (p1 u) 6 5 = 786432 * A₀ u ^ 6 * B₀ u ^ 4 := by
  have h := subresultant_end (p5 u) (b5 u) (786432 * A₀ u ^ 6 * B₀ u ^ 4)
  have h5 : ((b5 u) : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [b5, A₀, B₀, hu, map_ofNat] at ee
  have h := subresultant_step 0 (p4 u) (p5 u) (C (786432 * A₀ u ^ 6 * B₀ u ^ 4))
    (b4 u) (b5 u) _ _ (786432 * A₀ u ^ 6 * B₀ u ^ 4)
    (vec1_deg _ _) (natDegree_C _).le (vec1_lead _ _) h5 (step5 u) h
  have h4 : ((b4 u) : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [b4, A₀, hu, map_ofNat] at ee
  have h := subresultant_step 1 (p3 u) (p4 u) (p5 u)
    (b3 u) (b4 u) _ _ (786432 * A₀ u ^ 6 * B₀ u ^ 4)
    (vec2_deg _ _ _) (vec1_deg _ _) (vec2_lead _ _ _) h4 (step4 u) h
  have h3 : ((b3 u) : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [b3, hu, map_ofNat] at ee
  have h := subresultant_step 2 (p2 u) (p3 u) (p4 u)
    (b2 u) (b3 u) _ _ (786432 * A₀ u ^ 6 * B₀ u ^ 4)
    (vec3_deg _ _ _ _) (vec2_deg _ _ _) (vec3_lead _ _ _ _) h3 (step3 u) h
  have h2 : ((b2 u) : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [b2, hu, map_ofNat] at ee
  have h := subresultant_step 3 (p1 u) (p2 u) (p3 u)
    18 (b2 u) _ _ (786432 * A₀ u ^ 6 * B₀ u ^ 4)
    (vec4_deg _ _ _ _ _) (vec3_deg _ _ _ _) (vec4_lead _ _ _ _ _) h2 (step2 u) h
  have h1 : (18 : K) ≠ 0 := by
    intro e
    have ee := congrArg η e
    norm_num [map_ofNat] at ee
  have h := subresultant_step 4 (p0 u) (p1 u) (p2 u)
    1 18 _ _ (786432 * A₀ u ^ 6 * B₀ u ^ 4)
    (vec5_deg _ _ _ _ _ _) (vec4_deg _ _ _ _ _) (vec5_lead _ _ _ _ _ _) h1 (step1 u) h
  simpa only [one_pow, one_mul] using h

end WCertificate

end BeyondBox.Icosahedron
