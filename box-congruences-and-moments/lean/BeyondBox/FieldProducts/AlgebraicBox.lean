module

public import BeyondBox.FieldProducts.EmbeddingBox
public import BeyondBox.FieldProducts.Lattice
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Weighted coefficient classes and minimal polynomials
-/

@[expose] public section

noncomputable section

open Finset Function NumberField Polynomial
open scoped Classical

namespace BeyondBox.FieldProducts


variable {n k : ℕ} {K : Inside}

/-- The coefficient convention agrees with the box root equation. -/
def monicForm (x : Fin n → 𝓞 K) : Polynomial K :=
  X ^ n + ∑ i, C (x i : K) * X ^ (n - (i.val + 1))

theorem monic_coeff (x : Fin n → 𝓞 K) (i : Fin n) :
    (monicForm x).coeff (n - (i.val + 1)) = (x i : K) := by
  rw [monicForm, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add,
    finsetSum_coeff, sum_eq_single i]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · exact fun h ↦ (h (mem_univ _)).elim

theorem monicForm_injective :
    Injective (monicForm (n := n) (K := K)) := by
  intro x y h
  funext i
  apply RingOfIntegers.ext
  rw [← monic_coeff x i, h, monic_coeff]

theorem root_identifies {x y : Fin n → 𝓞 K} {z w : Closure}
    (hx : minpoly K z = monicForm x) (hy : minpoly K w = monicForm y)
    (he : z = w) : x = y := by
  apply monicForm_injective
  rw [← hx, ← hy, he]

/-- Independent integer coordinates, even after imposing a fixed modulus. -/
theorem integral_lattice (B : Module.Basis (Fin k) ℤ (𝓞 K)) {M : ℕ} (hM : 0 < M) :
    Injective (fun x : Fin k → ℕ ↦ ∑ j, x j • M • B j) := by
  intro x y he
  have h := Fintype.linearIndependent_iffₛ.mp B.linearIndependent
    (fun j ↦ ((x j * M : ℕ) : ℤ)) (fun j ↦ ((y j * M : ℕ) : ℤ))
    (by simpa only [natCast_zsmul, mul_smul] using he)
  funext i
  exact Nat.eq_of_mul_eq_mul_right hM (by exact_mod_cast h i)

/-- Every class contains all points of the small translated lattice used
in the weighted sample. -/
def InClass (a : Fin n → 𝓞 K) (M : ℕ) (x : Fin n → 𝓞 K) : Prop :=
  ∀ i, ∃ t : 𝓞 K, x i = a i + M • t

theorem slice_class (a : Fin n → 𝓞 K) (M : ℕ) (B : Module.Basis (Fin k) ℤ (𝓞 K))
    {D T : ℝ} {x} (hx : x ∈ Fintype.piFinset (coefficientSlice a (fun j ↦ M • B j) D T)) :
    InClass a M x := by
  intro i
  obtain ⟨u, _, hu⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
  refine ⟨∑ j, u j • B j, ?_⟩
  rw [← hu, latticePoint, Finset.smul_sum]
  exact congrArg (a i + ·) (sum_congr rfl fun j _ ↦ smul_comm _ _ _)

/-- A single archimedean constant suffices for all the fixed congruence
classes and all embeddings. -/
theorem lattice_constant [NumberField K] (a : Fin n → 𝓞 K) (b : Fin k → 𝓞 K) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ : K →+* ℂ, ∀ i,
      ‖σ (a i : K)‖ + ∑ j, ‖σ (b j : K)‖ ≤ D := by
  let F (p : (K →+* ℂ) × Fin n) := ‖p.1 (a p.2 : K)‖ + ∑ j, ‖p.1 (b j : K)‖
  obtain ⟨D, hD⟩ := (Set.finite_range F).bddAbove
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _),
    fun σ i ↦ (hD (show F (σ, i) ∈ Set.range F from ⟨_, rfl⟩)).trans (le_max_left _ _)⟩

end BeyondBox.FieldProducts
