module

public import BeyondBox.FieldParameters.Register
public import BeyondBox.FieldParameters.CRT

/-!
# A uniform translated-lattice input suffices for every test
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

variable {τ ν X : Type*} {A : Parameters τ ν} {θ : ℝ}

/-- Geometric coordinates with the ordinary gcd interpretation of content. -/
structure Plane (A : Parameters τ ν) where
  u : ν → ℤ
  v : ν → ℤ
  common : ∀ w h, h ∣ A.content w ↔ (h:ℤ) ∣ u w ∧ (h:ℤ) ∣ v w

namespace Plane

variable (J : Plane A) (G : Region θ)

/-- An unrestricted translated lattice in the real region, with no
sieving and no conditions of primitivity. -/
def count (box : Finset ν) (T Y : ℝ) (n r s : ℕ) : ℝ :=
  ((box.filter fun w ↦ A.delta w ≤ T ^ A.degree * Y ∧
    J.u w ≡ r [ZMOD n] ∧ J.v w ≡ s [ZMOD n]).card : ℝ)

/-- Barroero--Widmer Theorem 1.3, uniform in real cutoff, lattice step
and translation. The box contains every unbranched nonzero vector of
sup norm at most P. -/
def Unrestricted (box : Finset ν) (T D : ℝ) : Prop :=
  ∀ Y : ℝ, 0 < Y → ∀ n : ℕ, 0 < n → ∀ r s : ℕ,
    |J.count box T Y n r s - G.area T (Y ^ (2 / A.degree)) / (n:ℝ)^2| ≤
      D * (1 + P T / n)

variable {G J} {T D : ℝ} (E : Register ν X)

theorem divisibility_count (hz : ∀ w, E.vector w = E.Z.read (J.u w) (J.v w))
    (T : ℝ) (k : ℕ) (z : E.Z.Tuple) {h : ℕ} (hc : h.Coprime E.Z.q) :
    ∃ r s : ℕ, multiples (E.region A T k z) A.content h =
      J.count E.box T (E.H.amount A.bad k z) (h * E.Z.q) r s := by
  obtain ⟨r, s, he⟩ := E.Z.combined hc z
  refine ⟨r, s, ?_⟩
  unfold multiples count
  apply congrArg (fun s : Finset ν ↦ (s.card : ℝ))
  ext w
  simp only [Register.region, mem_filter, hz, J.common, ← he]
  tauto

theorem davenport (hT : 1 ≤ T) (hD : 0 ≤ D) (H : J.Unrestricted G E.box T D)
    (hz : ∀ w, E.vector w = E.Z.read (J.u w) (J.v w))
    (k : ℕ) (z : E.Z.Tuple) :
    Davenport (E.region A T k z) A.content E.Z.q (P T)
      (G.area T ((E.H.amount A.bad k z) ^ (2/A.degree))) D := by
  intro h hh hc
  have hp : 0 < h := (mem_Icc.mp hh).1
  obtain ⟨r, s, he⟩ := divisibility_count E hz T k z hc
  have hd := H _ (E.H.amount_pos A.bad k z) _ (mul_pos hp E.Z.pos) r s
  have heq (x : ℝ) : x / ((h:ℝ) * E.Z.q)^2 = x / (E.Z.q:ℝ)^2 / (h:ℝ)^2 := by ring
  rw [Nat.cast_mul, heq] at hd
  rw [he]
  refine hd.trans <| mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hD
  refine div_le_div_of_nonneg_left (zero_le_one.trans (height_one hT)) (by positivity) ?_
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast E.Z.pos)

end Plane

end BeyondBox.FieldParameters
