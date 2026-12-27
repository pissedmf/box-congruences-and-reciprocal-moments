module

public import BeyondBox.DigitMatrix.Profile

/-!
# Encoding nested spaces by first entry times
-/

@[expose] public section

noncomputable section

open Finset Module Submodule
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {m J : ℕ}

/-- Basis rows present in a given space. -/
def active (b : Fin m → Fin m → ℝ) (p : Fin J → Submodule ℝ (Fin m → ℝ))
    (j : Fin J) : Finset (Fin m) :=
  univ.filter (fun i => b i ∈ p j)

theorem active_iff (b : Fin m → Fin m → ℝ) (p : Fin J → Submodule ℝ (Fin m → ℝ))
    (i : Fin m) (j : Fin J) : i ∈ active b p j ↔ b i ∈ p j := by simp [active]

theorem active_mono (b : Fin m → Fin m → ℝ) {p : Fin J → Submodule ℝ (Fin m → ℝ)}
    (hp : Monotone p) : Monotone (active b p) := by
  intro j k hjk i hi
  exact (active_iff _ _ _ _).mpr (hp hjk ((active_iff _ _ _ _).mp hi))

theorem active_card (b : Fin m → Fin m → ℝ) (p : Fin J → Submodule ℝ (Fin m → ℝ))
    (hb : LinearIndependent ℝ b) (j : Fin J)
    (hs : span ℝ (b '' {i | b i ∈ p j}) = p j) :
    (active b p j).card = finrank ℝ (p j) := by
  let A := active b p j
  have h : Set.range (b ∘ ((↑) : ↥A → Fin m)) = b '' {i | b i ∈ p j} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (active_iff _ _ _ _).mp i.property, rfl⟩
    rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, (active_iff _ _ _ _).mpr hi⟩, rfl⟩
  have hcard := finrank_span_eq_card (hb.comp ((↑) : ↥A → Fin m) Subtype.val_injective)
  rw [h, hs, Fintype.card_coe] at hcard
  exact hcard.symm

/-- All coordinate changes in the finite dictionary, including singular ones. -/
def matrices (S : Finset (Fin m → ℝ)) : Finset (Fin m → Fin m → ℝ) :=
  Fintype.piFinset (fun _ => rowSet S)

/-- Recover a profile from a basis and its entry times. -/
def decode (b : Fin m → Fin m → ℝ) (t : Fin m → Fin (J + 1))
    (j : Fin J) : Submodule ℝ (Fin m → ℝ) :=
  span ℝ (b '' {i | (t i).val ≤ j.val})

/-- A list with at most `(J+1)^m` entries per matrix. -/
def profiles (S : Finset (Fin m → ℝ)) (J : ℕ) :
    Finset (Fin J → Submodule ℝ (Fin m → ℝ)) :=
  (matrices S ×ˢ (univ : Finset (Fin m → Fin (J + 1)))).image (fun z => decode z.1 z.2)

theorem profiles_card (S : Finset (Fin m → ℝ)) (J : ℕ) :
    (profiles S J).card ≤ (matrices S).card * (J + 1)^m := by
  unfold profiles
  apply le_trans card_image_le
  simp

theorem profile_mem (S : Finset (Fin m → ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (ξ : Fin m → ℝ) : profile S B ξ ∈ profiles S J := by
  obtain ⟨b, hrow, -, -, hs⟩ := adapted_basis (J := J) S hB ξ
  let p := profile (J := J) S B ξ
  let t : Fin m → Fin (J + 1) := fun i => ⟨delay (active b p) i, Nat.lt_succ_of_le (delay_le _ _)⟩
  refine mem_image.mpr ⟨(b, t), mem_product.mpr ⟨Fintype.mem_piFinset.mpr hrow, mem_univ _⟩, ?_⟩
  funext j
  change span ℝ (b '' {i | (t i).val ≤ j.val}) = p j
  have he : {i | (t i).val ≤ j.val} = {i | b i ∈ p j} := by
    ext i
    change delay (active b p) i ≤ j.val ↔ b i ∈ p j
    rw [← not_lt, ← notMem_iff_lt_delay (active_mono b (profile_monotone S hB ξ)), not_not]
    exact active_iff b p i j
  rw [he]
  exact (hs j).1

/-- Pointwise cover by a rectangular box in some admissible basis.
The sum of the width exponents is deterministic on a fixed profile. -/
theorem profile_cover (S : Finset (Fin m → ℝ)) {B R : ℝ} (hB : 0 ≤ B)
    (hR : R ≤ Real.exp (B * (J + 1 : ℝ))) (ξ : Fin m → ℝ) (hξ : ∀ i, |ξ i| ≤ 2 * R) :
    let p := profile (J := J) S B ξ
    ∃ b ∈ matrices S, LinearIndependent ℝ b ∧
      (∑ i, delay (active b p) i) = (∑ j, (m - finrank ℝ (p j))) ∧
      ∀ i, |b i ⬝ᵥ ξ| ≤ 2 * Real.exp B * Real.exp (B * (delay (active b p) i : ℝ)) := by
  intro p
  obtain ⟨b, hrow, hb, hl, hs⟩ := adapted_basis (J := J) S hB ξ
  refine ⟨b, Fintype.mem_piFinset.mpr hrow, hb, ?_, ?_⟩
  · rw [sum_delay]
    exact sum_congr rfl fun j _ => by rw [active_card b p hb j (hs j).1]
  intro i
  have h1 : 1 ≤ 2 * Real.exp B := by linarith [Real.one_le_exp hB]
  rcases (delay_le (active b p) i).eq_or_lt with he | hi
  · rw [he]
    rcases hl i with h | ⟨k, hk⟩
    · exact h.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1)
    rw [hk, Pi.basisFun_apply, single_dotProduct, one_mul]
    refine (hξ k).trans ((mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
    rw [show B * (J + 1 : ℝ) = B + B * J by ring, Real.exp_add, mul_assoc]
  let j : Fin J := ⟨delay (active b p) i, hi⟩
  have hm : i ∈ active b p j := by
    by_contra hn
    exact (Nat.lt_irrefl _) ((notMem_iff_lt_delay
      (active_mono b (profile_monotone S hB ξ)) j i).mp hn)
  exact ((hs j).2 i ((active_iff _ _ _ _).mp hm)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le h1)

end BeyondBox.DigitMatrix
