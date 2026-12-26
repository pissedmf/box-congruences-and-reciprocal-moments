module

public import BeyondBox.Thin.Sides

/-!
# Counting divisors supported outside a prescribed set
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {i' j' : ℕ}

def allowed (E : Finset ℕ) (n : ℕ) := n.divisors.filter fun d => ¬present E d

def tau (E : Finset ℕ) (n : ℕ) : ℝ := (allowed E n).card

theorem tau_nn (E : Finset ℕ) (n : ℕ) : 0 ≤ tau E n := by unfold tau; positivity

theorem tau_le (E : Finset ℕ) (n : ℕ) : tau E n ≤ n.divisors.card :=
  Nat.cast_le.mpr (card_le_card (filter_subset _ _))

@[simp] theorem tau_empty (n : ℕ) : tau ∅ n = n.divisors.card := by
  simp [tau,allowed,present]

theorem absent_one (h : ∀ p ∈ E, Nat.Prime p) : ¬present E 1 := by
  rintro ⟨p,hp,hd⟩
  exact (h p hp).ne_one (Nat.eq_one_of_dvd_one hd)

theorem tau_one (h : ∀ p ∈ E, Nat.Prime p) : tau E 1 = 1 := by
  simp [tau,allowed,filter_singleton,absent_one h]

theorem tau_prime (h : ∀ p ∈ E, Nat.Prime p) (hp : p.Prime) :
    tau E p = if p ∈ E then (1:ℝ) else 2 := by
  have hh : present E p ↔ p ∈ E := by
    refine ⟨?_,fun he => ⟨p,he,dvd_refl _⟩⟩
    rintro ⟨q,hq,hd⟩
    rwa [← (Nat.prime_dvd_prime_iff_eq (h q hq) hp).mp hd]
  by_cases he : p ∈ E <;> simp [tau,allowed,hp.divisors,hh,he,filter_insert,filter_singleton,absent_one h,hp.ne_one.symm]

theorem tau_mul (E : Finset ℕ) (i j : ℕ) : tau E (i*j) ≤ tau E i * tau E j := by
  let s := allowed E i ×ˢ allowed E j
  have h : allowed E (i*j) ⊆ s.image (fun x => x.1*x.2) := by
    intro d hd
    obtain ⟨he,hf⟩ := mem_filter.mp hd
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp he
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul hn⟩,
        inherit_absence hf (dvd_mul_right _ _)⟩,
       mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul hn⟩,
        inherit_absence hf (dvd_mul_left _ _)⟩⟩,rfl⟩
  have he := (card_le_card h).trans card_image_le
  unfold s at he
  rw [card_product] at he
  unfold tau
  exact_mod_cast he

theorem factors (hn : 0 < n) :
    (n.primeFactors.card:ℝ)*log 2 ≤ log n.divisors.card := by
  have hl : 2^n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne',← prod_const]
    apply Finset.prod_le_prod
    intro p hp
    exact Nat.succ_le_succ (Nat.pos_of_ne_zero
      (show n.factorization p ≠ 0 from Finsupp.mem_support_iff.mp hp))
  have hi : (2:ℝ)^n.primeFactors.card ≤ n.divisors.card := by exact_mod_cast hl
  simpa only [log_pow] using log_le_log (by positivity) hi

end Thin

end BeyondBox.Pairs
