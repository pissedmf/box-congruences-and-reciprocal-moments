module

public import BeyondBox.CubicFourier.Model
public import BeyondBox.CubicFourier.Windows

/-!
# Exact regrouping of the physical count in each vertical arithmetic progression
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Icosahedron SquareAlgebra

variable {N p q r : ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {X : Type*} [AddCommGroup X]

namespace Grid

def physical (T : Grid X p q r) (E : Slots p q r ≃+* ZMod N)
    (m v : ZMod N) (Y : Finset ℤ) (g : ℤ → ℂ) : ℂ :=
  ∑ x ∈ T.S, T.w x * ∑ y ∈ Y with E.symm (v + m * ((y : ℤ) : ZMod N)) ∈ T.localRoots x, g y

theorem assemble_physical (T : Grid X p q r) (E : Slots p q r ≃+* ZMod N)
    (m : ℕ) (v : ZMod N) (Y : Finset ℤ) (g : ℤ → ℂ)
    (H Q M : ℝ) (P : PoissonLine N H m Q M)
    (hmass : ∀ z, P.mass z =
      ((m : ℂ) * Q ^ 2 / H ^ 3) * ∑ y ∈ Y with ((y : ℤ) : ZMod N) = z, g y) :
    T.assemble (H / m) E m v P.mass =
      T.physical E m v Y g / ((H : ℂ) ^ 5 / (Q ^ 2 * (m : ℂ) ^ 3)) := by
  have h (x : X) :
      (∑ z ∈ allowed E m v (T.localRoots x), P.mass z) =
      ((m : ℂ) * Q ^ 2 / H ^ 3) * ∑ y ∈ Y with E.symm (v + m * ((y : ℤ) : ZMod N)) ∈ T.localRoots x, g y := by
    simp_rw [hmass]
    rw [← mul_sum, sum_fiberwise_eq_sum_filter]
    simp [allowed]
  change (∑ x ∈ T.S, T.w x * ∑ z ∈ allowed E m v (T.localRoots x), P.mass z) /
    (((H / m : ℝ) : ℂ) ^ 2) = _
  simp_rw [h, mul_left_comm (T.w _)]
  rw [← mul_sum, Complex.ofReal_div, Complex.ofReal_natCast]
  change ((m : ℂ) * Q ^ 2 / H ^ 3) * T.physical E m v Y g / _ = _
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_inv]
  ring

end Grid

def Required (q : ℕ) (D U V : ℤ) :=
  q.Coprime (D * J D U).natAbs ∧ q ^ 2 ∣ (R D U V).natAbs

theorem required_iff (q : ℕ) (D U V : ℤ) :
    Required q D U V ↔ q.Coprime (D * J D U).natAbs ∧ (q : ℤ) ^ 2 ∣ R D U V := by
  rw [← Nat.cast_pow, Int.natCast_dvd]
  rfl

theorem required_mul {a b : ℕ} (h : a.Coprime b) (D U V : ℤ) :
    Required (a*b) D U V ↔ Required a D U V ∧ Required b D U V := by
  have h' := (h.pow_left 2).pow_right 2
  unfold Required
  rw [Nat.coprime_mul_iff_left, mul_pow]
  exact ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x, (dvd_mul_right _ _).trans z⟩,
    ⟨y, (dvd_mul_left _ _).trans z⟩⟩,
    fun ⟨⟨x,y⟩,u,v⟩ => ⟨⟨x,u⟩,h'.mul_dvd_of_dvd_of_dvd y v⟩⟩

theorem required_prime (D U V : ℤ) :
    (V : ZMod (p ^ 2)) ∈ roots ((D : ZMod (p ^ 2)),U) ↔ Required p D U V := by
  have hJ : reduce p ((D : ZMod (p ^ 2)) * J (D : ZMod (p ^ 2)) U) =
      ((D * J D U : ℤ) : ZMod p) := by simp [J, map_ofNat]
  have hR : R (D : ZMod (p ^ 2)) U V = ((R D U V : ℤ) : ZMod (p ^ 2)) := by simp [R]
  rw [roots_mem, valid, Required, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
  change reduce p ((D : ZMod (p ^ 2)) * J (D : ZMod (p ^ 2)) U) ≠ 0 ∧ R (D : ZMod (p ^ 2)) U V = 0 ↔ _
  rw [hJ, hR, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd, Int.natCast_dvd]

def affineSite (p m : ℕ) (a b : ℤ) : Site Lattice p :=
  ⟨place m (p ^ 2), (a,b)⟩

def coset (m : ℕ) (a x : ℤ) := a + m * x

theorem at_affine (n m : ℕ) (a b : ℤ) (x : Lattice) :
    (affineSite n m a b).atPoint x =
      ((coset m a x.1 : ZMod (n ^ 2)), (coset m b x.2 : ZMod (n ^ 2))) := by
  simp [affineSite, Site.atPoint, place, coset, add_comm]

def progression (p q r m : ℕ) (a b : ℤ) (S : Finset Lattice) (w : Lattice → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) : Grid Lattice p q r :=
  ⟨S,w,hw,affineSite p m a b,affineSite q m a b,affineSite r m a b⟩

omit [NeZero N] in
theorem roots_crt (E : Slots p q r ≃+* ZMod N)
    (hpq : p.Coprime q) (hpqr : (p*q).Coprime r) (m : ℕ) (a b c : ℤ)
    (S : Finset Lattice) (w : Lattice → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (x : Lattice) (y : ℤ) :
    E.symm ((c : ZMod N) + (m : ZMod N) * ((y : ℤ) : ZMod N)) ∈ (progression p q r m a b S w hw).localRoots x ↔
    Required (p*q*r) (coset m a x.1) (coset m b x.2) (coset m c y) := by
  have hc : ((c : ZMod N) + (m : ZMod N) * ((y : ℤ) : ZMod N)) = (coset m c y : ZMod N) := by simp [coset]
  have he : E.symm (coset m c y : ZMod N) =
      (((coset m c y : ZMod (p ^ 2)),(coset m c y : ZMod (q ^ 2))),
        (coset m c y : ZMod (r ^ 2))) := by
    rw [map_intCast]
    ext <;> simp
  rw [hc, he, required_mul hpqr, required_mul hpq]
  simp only [Grid.localRoots, progression, at_affine, mem_product, required_prime]

end BeyondBox.CubicFourier
