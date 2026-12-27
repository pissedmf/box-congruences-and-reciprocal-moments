module

public import BeyondBox.GranvilleCount.Sigma
public import BeyondBox.GranvilleCount.Coprime

/-!
# The local baseline below the modulus and restricted-density domination
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {q u : ℕ} {A : ℕ → ℕ → ℝ} {B : ℝ}

theorem Density.dominate {ρ τ : ℕ → ℕ → ℝ} (h : Density ρ)
    (hn : ∀ m k, 0 ≤ τ m k) (hle : ∀ m k, τ m k ≤ ρ m k) : Density τ where
  zero := fun m k hmk ↦ le_antisymm ((hle m k).trans_eq (h.zero m k hmk)) (hn m k)
  nonneg := hn
  decay := by
    intro ε he
    obtain ⟨C,hC,h⟩ := h.decay ε he
    exact ⟨C,hC,fun m k hp ↦ (hle m k).trans (h m k hp)⟩

theorem omit_modulus {a f : ℕ → ℝ} (hq : q ≠ 0)
    (ha : ∀ p : ℕ, p.Prime → 0 < a p) (hb : HasProd (fun p : Nat.Primes ↦ a p) B)
    (h₁ : ∀ p : ℕ, p.Prime → p ∣ q → a p = 1)
    (h₂ : ∀ p : ℕ, p.Prime → ¬p ∣ q → f p = a p) :
    HasProd (fun p : Nat.Primes ↦ f p) (B * ∏ p ∈ q.primeFactors, f p) := by
  let W := fun (p h : ℕ) ↦ if h = 0 then a p else f p
  have ha' : ∀ p : ℕ, p.Prime → 0 < W p 0 := fun p hp ↦ ha p hp
  have hb' : HasProd (fun p : Nat.Primes ↦ W p 0) B := hb
  have he : normalized W q = ∏ p ∈ q.primeFactors, f p := by
    rw [normalized, ite_eq_right hq]
    refine prod_congr rfl fun p hp ↦ ?_
    have hn : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hp
    simp [W, hn, h₁ p hp hd]
  rw [← he]
  refine (normalized_product ha' hb' hq).congr_fun fun p ↦ ?_
  unfold W
  split
  · rename_i h
    have h' := (Nat.factorization_eq_zero_iff q (p:ℕ)).mp h
    exact h₂ p p.property ((h'.resolve_left (not_not.mpr p.property)).resolve_right hq)
  · rfl

theorem baseline_match (hA : LocalLaw A)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) (hu : u ≠ 0) (hq : q ≠ 0) (hd : u ∣ q)
    {a : ℕ → ℝ} {b : ℝ} (ha : ∀ p : ℕ, p.Prime → 0 < a p)
    (hb' : HasProd (fun p : Nat.Primes ↦ a p) b)
    (h₁ : ∀ p : ℕ, p.Prime → p ∣ q → a p = 1)
    (h₂ : ∀ p : ℕ, p.Prime → ¬p ∣ q → A p 0 = a p) :
    (∏ p ∈ q.primeFactors, A p (u.factorization p)) * b = B * normalized A u := by
  rw [mul_comm]
  refine (omit_modulus (f := fun p ↦ A p (u.factorization p)) hq ha hb' h₁
    (fun p hp hn ↦ ?_)).unique (normalized_product hA.positive hb hu)
  rw [Nat.factorization_eq_zero_of_not_dvd (fun he ↦ hn (dvd_trans he hd))]
  exact h₂ p hp hn

/-- Off-modulus primitivity cancels exactly the missing baseline factors,
also when the modulus includes a factor 4. -/
theorem plane_match (hA : LocalLaw A)
    (hbase : ∀ p : ℕ, p.Prime → A p 0 = 1 - 1/(p:ℝ)^2)
    (hu : u ≠ 0) (hq : q ≠ 0) (hd : u ∣ q) :
    (∏ p ∈ q.primeFactors, A p (u.factorization p)) * primitiveMass q =
      primitiveMass 1 * normalized A u := by
  refine baseline_match hA (all_primes_product.congr_fun (fun p ↦ hbase p p.property)) hu hq hd
    (a := primeBase q) (fun p hp ↦ ?_) (primitiveMass_product q) (fun p _ h ↦ ?_)
    (fun p hp h ↦ ?_)
  · by_cases h : p ∣ q
    · simp [primeBase, h]
    · rw [primeBase, ite_eq_right h, ← hbase p hp]
      exact hA.positive p hp
  · simp [primeBase, h]
  · simp [primeBase, h, hbase p hp]

theorem line_match (hA : LocalLaw A)
    (hbase : ∀ p : ℕ, p.Prime → A p 0 = 1)
    (hu : u ≠ 0) (hq : q ≠ 0) (hd : u ∣ q) :
    (∏ p ∈ q.primeFactors, A p (u.factorization p)) = normalized A u := by
  have hb : HasProd (fun p : Nat.Primes ↦ A p 0) 1 :=
    hasProd_one.congr_fun (fun p ↦ hbase p p.property)
  simpa only [mul_one, one_mul] using baseline_match hA hb hu hq hd
    (a := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) hasProd_one (fun _ _ _ ↦ rfl)
    (fun p hp _ ↦ hbase p hp)

/-- Each exceptional prime may use its own fixed root-count bound. -/
theorem local_law_of_bounds {bad : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hbase : ∀ p : ℕ, p.Prime → 1/2 ≤ A p 0)
    (hpos : ∀ p : ℕ, p.Prime → ∀ h, 0 ≤ A p h)
    (hanti : ∀ p : ℕ, p.Prime → Antitone (A p))
    (good : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ h : ℕ, 0 < h →
      A p h * ((p:ℝ)^h)^2 ≤ D)
    (exceptional : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (p.Prime → p ∈ bad →
      ∀ h : ℕ, 0 < h → A p h * ((p:ℝ)^h)^2 ≤ C)) : LocalLaw A := by
  choose C hC h using exceptional
  have hs : 0 ≤ ∑ p ∈ bad, C p := sum_nonneg fun p _ ↦ hC p
  let K := 1 + D + ∑ p ∈ bad, C p
  have hK : 1 ≤ K := by unfold K; linarith
  have ha : ∀ p : ℕ, p.Prime → 0 < A p 0 := fun p hp ↦
    lt_of_lt_of_le (by norm_num) (hbase p hp)
  refine ⟨ha,hpos,hanti,2*K,by linarith,fun p hp i hi ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (ha p hp)]
  have hl : K ≤ 2*K*A p 0 := by nlinarith [hbase p hp]
  refine le_trans ?_ hl
  by_cases he : p ∈ bad
  · refine (h p hp he i hi).trans ?_
    exact (single_le_sum (f := C) (fun p _ ↦ hC p) he).trans
      (le_add_of_nonneg_left (by positivity))
  · refine (good p hp he i hi).trans ?_
    unfold K
    linarith

end BeyondBox.GranvilleCount
