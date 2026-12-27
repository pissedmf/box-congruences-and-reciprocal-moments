module

public import BeyondBox.SphereRestriction.Taylor
public import BeyondBox.SphereRestriction.Kernel

/-!
# The corrected quadratic term in arbitrary sphere coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

def adjusted (H : Bil) (r : ℂ) : Bil :=
  fun i j => H i j + H j i - if i = j then r else 0

lemma lin_comb (x u v : CPt) (a b : ℂ) :
    lin x (a • u + b • v) = a * lin x u + b * lin x v := by
  unfold lin
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma bil_right (H : Bil) (x u v : CPt) (a b : ℂ) :
    bil H x (a • u + b • v) = a * bil H x u + b * bil H x v := by
  unfold bil
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma bil_left (H : Bil) (x u v : CPt) (a b : ℂ) :
    bil H (a • u + b • v) x = a * bil H u x + b * bil H v x := by
  unfold bil
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma bil_adjusted (H : Bil) (r : ℂ) (u v : CPt) :
    bil (adjusted H r) u v = bil H u v + bil H v u - r * lin u v := by
  have ht : (∑ i, ∑ j, H j i * u i * v j) = bil H v u := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hd : (∑ i, ∑ j, (if i = j then r else 0) * u i * v j) = r * lin u v := by
    simp [ite_mul, lin, Finset.mul_sum, mul_assoc]
  rw [← ht, ← hd]
  simp only [bil, adjusted, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]

lemma bil_symm (H : Bil) (r : ℂ) (u v : CPt) :
    bil (adjusted H r) u v = bil (adjusted H r) v u := by
  have hl : lin u v = lin v u := sum_congr rfl fun _ _ => mul_comm _ _
  rw [bil_adjusted, bil_adjusted, hl, add_comm]

/-- The radial correction in the Hessian is also the exact linear-term
correction on the sphere at a critical point. -/
lemma sphere_remainder {x y : CPt} {r p h : ℂ} {H : Bil}
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1)
    (he : p = h + lin (r • x) (y-x) + bil H (y-x) (y-x)) :
    2 * (p-h) = bil (adjusted H r) (y-x) (y-x) := by
  have hq : 2 * lin x (y-x) + lin (y-x) (y-x) = 0 := by
    calc
      _ = (∑ i, y i ^ 2) - ∑ i, x i ^ 2 := by
        simp only [lin, Pi.sub_apply, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hy, hx, sub_self]
  rw [he, lin_smul, bil_adjusted]
  linear_combination r * hq

/-- The two coordinate directions on a smooth sphere chart. -/
structure TangentPair (x u v : CPt) : Prop where
  fst : lin x u = 0
  snd : lin x v = 0
  independent : ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0
  normal : ∀ z : CPt, lin u z = 0 → lin v z = 0 → ∃ r : ℂ, ∀ i, z i = r * x i

private lemma bil_eq_lin (A : Bil) (u v : CPt) :
    bil A u v = lin u (fun i => ∑ j, A i j * v j) := by
  unfold bil lin
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Nondegeneracy of the binary quadratic part in any tangent basis. -/
theorem Morse.binary_discriminant {b : ℕ} {c : Coeff b} (hm : Morse c) (x : UnitSite)
    (hx : sphereGradient c x = 0) {u v : CPt} (hpair : TangentPair (liftReal x.val) u v)
    (H : Bil) (hH : ∀ i j, H i j + H j i = (hessian c x i j : ℂ)) :
    let A := adjusted H (dot x (gradient c x))
    bil A u v ^ 2 - bil A u u * bil A v v ≠ 0 := by
  let A := adjusted H (dot x (gradient c x))
  have hsym : bil A v u = bil A u v := bil_symm _ _ _ _
  have hk (a d : ℂ) (h1 : a * bil A u u + d * bil A u v = 0)
      (h2 : a * bil A u v + d * bil A v v = 0) : a = 0 ∧ d = 0 := by
    let w := a • u + d • v
    have ht : lin (liftReal x.val) w = 0 := by
      unfold w
      rw [lin_comb, hpair.fst, hpair.snd]
      ring
    have h3 : bil A u w = 0 := (bil_right _ _ _ _ _ _).trans h1
    have h4 : bil A v w = 0 := by unfold w; rw [bil_right, hsym, h2]
    rw [bil_eq_lin] at h3 h4
    obtain ⟨r, hr⟩ := hpair.normal _ h3 h4
    apply hpair.independent
    refine (hm.complex_kernel x hx w r ht ?_).1
    intro i
    simpa [A, adjusted, hH, sub_mul, ite_mul, sum_sub_distrib] using! hr i
  change bil A u v ^ 2 - bil A u u * bil A v v ≠ 0
  intro hd
  obtain ⟨hB, hA⟩ := hk (bil A u v) (-bil A u u) (by ring) (by linear_combination hd)
  have h0 := hk 1 0 (by simp [neg_eq_zero.mp hA]) (by simp [hB])
  exact one_ne_zero h0.1

end BeyondBox.SphereRestriction
