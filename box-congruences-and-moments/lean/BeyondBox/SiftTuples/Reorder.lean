module

public import BeyondBox.SiftTuples.Double
public import BeyondBox.SiftTuples.Reserve
public import Mathlib.Logic.Equiv.Basic

/-!
# Extracting the reserve-list saving from the exceptional bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

namespace SieveBox

variable {ι J ρ τ : Type*} [Fintype ι] [Fintype ρ] [Fintype τ]

def width (B : BandPlan J ρ) : ℝ := (B.b : ℝ) - B.a

def size (D : SieveBox ι J ρ) := width D.large * ∏ i, width (D.rest i)

def fair (D : SieveBox ι J ρ) (K : ℕ) := D.large.coin K * ∏ i, (D.rest i).coin K

def price (D : SieveBox ι J ρ) (K c : ℕ) (L W ε : ℝ) :=
  let C : ℝ := 2 ^ (Fintype.card ρ * (K-1) + 1)
  (C + ε) ^ Fintype.card ι * (L * (C * D.saving c + ε) + W * (C + ε))

theorem budget_eq (D : SieveBox ι J ρ) (K c : ℕ) (L W ε : ℝ) :
    D.budget K c L W ε = D.size * D.fair K * D.price K c L W ε := by
  simp only [budget, BandPlan.budget, price, size, fair, width, mul_one, prod_mul_distrib,
    prod_const, card_univ]
  ring

def shareFor (D : SieveBox ι J ρ) (K : ℕ) (f : τ → ρ) : ℝ :=
  (∏ j, listShare K (D.large.L (f j)).card) *
    ∏ i, ∏ j, listShare K ((D.rest i).L (f j)).card

theorem split_shares (D : SieveBox ι J (ρ ⊕ τ)) (K : ℕ) :
    D.fair K = D.shareFor K (Sum.inl : ρ → ρ ⊕ τ) * D.shareFor K (Sum.inr : τ → ρ ⊕ τ) := by
  simp only [fair, BandPlan.coin, Fintype.prod_sum_type, shareFor, prod_mul_distrib]
  ring

theorem size_nonneg (D : SieveBox ι J ρ) : 0 ≤ D.size := by
  have h (B : BandPlan J ρ) : 0 ≤ width B := sub_nonneg.mpr (by exact_mod_cast B.ordered)
  exact mul_nonneg (h _) (prod_nonneg fun _ _ => h _)

theorem share_nonneg (D : SieveBox ι J ρ) (K : ℕ) (f : τ → ρ) :
    0 ≤ D.shareFor K f :=
  mul_nonneg (prod_nonneg fun _ _ => listShare_nonneg _ _)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => listShare_nonneg _ _)

/-- It is enough that the reserve lists save a prescribed power, with the
price of the largest-variable prime test and all list constants taken out. -/
theorem reserve_price (D : SieveBox ι J (ρ ⊕ τ)) (K c : ℕ) (L W ε : ℝ)
    {X γ η : ℝ} (hx : 0 < X)
    (hr : D.shareFor K (Sum.inr : τ → ρ ⊕ τ) ≤ X ^ (-γ))
    (hp : D.price K c L W ε ≤ X ^ (γ - η/2)) :
    D.budget K c L W ε ≤ D.size * D.shareFor K (Sum.inl : ρ → ρ ⊕ τ) * X ^ (-(η/2)) := by
  have hn := D.share_nonneg K (Sum.inr : τ → ρ ⊕ τ)
  have h₀ := mul_le_mul_of_nonneg_left hp hn
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hx.le _))
  rw [← Real.rpow_add hx, show -γ + (γ - η/2) = -(η/2) by ring] at h₁
  rw [D.budget_eq, D.split_shares, ← mul_assoc, mul_assoc _ (D.shareFor K Sum.inr)]
  exact mul_le_mul_of_nonneg_left h₁ (mul_nonneg D.size_nonneg (D.share_nonneg _ _))

end SieveBox

end BeyondBox.SiftTuples

/-!
# Choosing any of the k plus one factors as the prime sieve variable
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι ρ τ J : Type*} [Fintype ι] [Fintype ρ] [Fintype τ]
  {Ω : Finset (Option ι → ℕ)}

/-- Exchange a selected coordinate with the modulus, so the residual indexing
does not depend on the selection. -/
def remaining (l : Option ι) (x : Ω) (i : ι) :=
  x.val (Equiv.swap (none : Option ι) l (some i))

def distinguished (l : Option ι) (x : Ω) := x.val l

omit [Fintype ι] in
theorem split_injective (l : Option ι) :
    Function.Injective (fun x : Ω => (remaining l x, distinguished l x)) := by
  intro x y h
  apply Subtype.ext
  funext j
  obtain ⟨k,rfl⟩ := (Equiv.swap (none : Option ι) l).surjective j
  cases k with
  | none =>
    rw [Equiv.swap_apply_left]
    exact (congrArg Prod.snd h : distinguished l x = distinguished l y)
  | some i => exact congrFun (congrArg Prod.fst h) i

def tupleProduct (x : Ω) := x.val none * ∏ i, x.val (some i)

theorem reorder_product (l : Option ι) (x : Ω) :
    (∏ i, remaining l x i) * distinguished l x = tupleProduct x := by
  have hx := Equiv.prod_comp (Equiv.swap (none : Option ι) l) x.val
  rw [Fintype.prod_option, Fintype.prod_option, Equiv.swap_apply_left] at hx
  rw [mul_comm]
  exact hx

theorem shifted_eq (l : Option ι) (x : Ω) (s : ℤ) :
    ((↑(∏ i, remaining l x i) : ℤ) * distinguished l x + s).natAbs =
      ((tupleProduct x : ℤ) + s).natAbs := by
  rw [← Int.natCast_mul, reorder_product]

/-- Uniform double failure estimate on an arbitrary finite domain of tuples.
The volume and the fair primary probability appear explicitly. -/
theorem reordered_double_failure (D : SieveBox ι J (ρ ⊕ τ)) (l : Option ι)
    (A : Finset Ω) (s : ℤ) {K c r : ℕ} {ε : ℝ}
    (hl : ∀ x ∈ A, D.large.failsAll K (distinguished l x))
    (ho : ∀ x ∈ A, ∀ i, (D.rest i).failsAll K (remaining l x i))
    (hc : 0 < c) (hs : 2 * r ≤ c)
    (hd : ∀ y : ι → ℕ, (∀ i, y i ∈ Ico (D.rest i).a (D.rest i).b) →
      0 < (∏ i, y i) * s.natAbs ∧ (∏ i, y i) * s.natAbs < 2 ^ r)
    (hz : ∀ x ∈ A, ∀ p ∈ D.large.extra, p < ((tupleProduct x : ℤ) + s).natAbs)
    (ha : D.large.Accuracy K ε) (hb : ∀ i, (D.rest i).Accuracy K ε)
    (μ ν : Ω → ℝ) {L W E : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hμ : ∀ x ∈ A, Nat.Prime ((tupleProduct x : ℤ) + s).natAbs → μ x ≤ L)
    (hν : ∀ x ∈ A, ν x ≤ W)
    (hp : (∑ x ∈ A with ¬Nat.Prime ((tupleProduct x : ℤ) + s).natAbs, μ x) ≤ E)
    {X γ η : ℝ} (hx : 0 < X)
    (hr : D.shareFor K (Sum.inr : τ → ρ ⊕ τ) ≤ X ^ (-γ))
    (ht : D.price K c L W ε ≤ X ^ (γ - η/2)) :
    (∑ x ∈ A, (μ x + ν x)) ≤
      E + D.size * D.shareFor K (Sum.inl : ρ → ρ ⊕ τ) * X ^ (-(η/2)) := by
  refine le_trans ?_ (add_le_add le_rfl (D.reserve_price K c L W ε hx hr ht))
  refine D.double_failure A (remaining l) (distinguished l) (fun y => ∏ i, y i) s
    (split_injective l) hl ho hc hs hd ?_ ha hb μ ν hL hW ?_ hν ?_
  · simpa only [shifted_eq] using hz
  · simpa only [shifted_eq] using hμ
  · simpa only [shifted_eq] using hp

end BeyondBox.SiftTuples
