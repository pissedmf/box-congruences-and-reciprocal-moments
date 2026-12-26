module

public import BeyondBox.Geometry.Cartesian
public import BeyondBox.Products
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Optimizing the scalar sparse comparison

The substitution Lᵢ = p^(θᵢ) converts the linear constraints on exponents
to the multiplicative budget of the box library. For the full multilinear
support, its existing conductor allocation gives the minimizing weights.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox

variable {α ι : Type*} {p K : ℕ} [Fact p.Prime] {B : ℝ}

theorem prime_phi {A : Finset α} (f : α → ZMod p) (hA : A.Nonempty)
    (hi : Set.InjOn f A) (t : ℝ) :
    phi A f t = max 1 ((A.card : ℝ) / (p : ℝ)^t) := by
  have hp : Fact (Nat.card (ZMod p)).Prime := ⟨by rw [Nat.card_zmod]; exact Fact.out⟩
  have htop (b : ZMod p) : slice A f ⊤ b = A := by simp [slice]
  have hc : Lattice.charge (⊤ : AddSubgroup (ZMod p)) t = (p : ℝ)^t := by
    rw [Lattice.charge, AddSubgroup.card_top, Nat.card_zmod]
  apply le_antisymm
  · obtain ⟨T,b,e⟩ := phi_attained A f t
    rw [e]
    rcases T.eq_bot_or_eq_top_of_prime_card with rfl | rfl
    · have hz : (slice A f ⊥ b).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        apply hi (mem_slice.mp hx).1 (mem_slice.mp hy).1
        have h₁ : f x = b := by simpa [sub_eq_zero] using (mem_slice.mp hx).2
        have h₂ : f y = b := by simpa [sub_eq_zero] using (mem_slice.mp hy).2
        exact h₁.trans h₂.symm
      apply le_trans _ (le_max_left _ _)
      simpa [Lattice.charge] using (Nat.cast_le.mpr hz :
        ((slice A f ⊥ b).card : ℝ) ≤ (↑(1 : ℕ) : ℝ))
    · rw [htop, hc]
      exact le_max_right _ _
  · apply max_le (one_le_phi hA _ _)
    simpa only [htop, hc] using slice_le A f t ⊤ 0

namespace Sparse

variable [Fintype ι] [DecidableEq ι] {S : ι → Finset ℤ} {Λ : Finset (ι → ℕ)}

/-- The polytope Θ. -/
def Admissible (Λ : Finset (ι → ℕ)) (θ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ ∀ e ∈ Λ, ∑ i, (e i : ℝ) * θ i ≤ 1

/-- Scalar case of the measured-grid comparison on a given list.
The loss B includes the volume raised to epsilon. -/
def Comparison (p : ℕ) [Fact p.Prime] (S : ι → Finset ℤ) (Λ : Finset (ι → ℕ)) (K : ℕ) (B : ℝ) : Prop :=
  ∀ (θ : ι → ℝ), Admissible Λ θ →
    ∀ (F : Path.Systems ι p) (E : Finset (ι → ℤ)), E ⊆ box S →
      (∀ x ∈ E, Path.Good Λ F K x) →
      (E.card : ℝ) ≤ B * ∏ i, phi (S i) (fun x => (x : ZMod p)) (θ i)

omit [DecidableEq ι] in
theorem budget_eq (p : ℕ) [Fact p.Prime] (θ : ι → ℝ) (e : ι → ℕ) :
    budget e (fun i => (p : ℝ) ^ (θ i)) univ =
      (p : ℝ) ^ (∑ i, (e i : ℝ) * θ i) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [budget, Real.rpow_sum_of_pos hp]
  exact prod_congr rfl fun i _ => by rw [mul_comm, Real.rpow_mul_natCast hp.le]

theorem prime_one (p : ℕ) [Fact p.Prime] : 1 < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

omit [DecidableEq ι] in
theorem weights (L : ι → ℝ) (hl : ∀ i, 1 ≤ L i) (hf : Path.Fits Λ L p) :
    Admissible Λ (fun i => Real.logb p (L i)) := by
  have hp := prime_one p
  refine ⟨fun i => Real.logb_nonneg hp (hl i), fun e he => ?_⟩
  apply (Real.rpow_le_rpow_left_iff hp).mp
  rw [Real.rpow_one, ← budget_eq p (fun i => Real.logb p (L i)) e]
  simp only [Real.rpow_logb (zero_lt_one.trans hp) hp.ne' (zero_lt_one.trans_le (hl _))]
  exact hf e he

theorem lengths (h : Comparison p S Λ K B)
    (hn : ∀ i, (S i).Nonempty)
    (hi : ∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i))
    (L : ι → ℝ) (hl : ∀ i, 1 ≤ L i) (hu : ∀ i, L i ≤ (S i).card)
    (hf : Path.Fits Λ L p) (F : Path.Systems ι p)
    (E : Finset (ι → ℤ)) (he : E ⊆ box S) (hg : ∀ x ∈ E, Path.Good Λ F K x) :
    (E.card : ℝ) ≤ B * ∏ i, ((S i).card : ℝ) / L i := by
  refine (h _ (weights L hl hf) F E he hg).trans_eq ?_
  congr 1
  apply prod_congr rfl
  intro i _
  have hp := prime_one p
  have hx := zero_lt_one.trans_le (hl i)
  rw [prime_phi _ (hn i) (hi i), Real.rpow_logb (zero_lt_one.trans hp) hp.ne' hx,
    max_eq_right ((one_le_div hx).mpr (hu i))]

theorem multilinear (h : Comparison p S (Grid.rect (fun _ => 1)) K B)
    (hn : ∀ i, (S i).Nonempty)
    (hi : ∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) :
    MultiBound p S K B := by
  let H (i) := ((S i).card : ℝ)
  have hH (i) : 1 ≤ H i := Nat.one_le_cast.mpr (hn i).card_pos
  obtain ⟨L, hL, hopt⟩ := allocate_lcm hH (fun _ => NeZero.pos p)
  have hf : Path.Fits (Grid.rect fun _ => 1) L p := by
    apply Grid.rect_fits hL.lower
    rw [budget_one]
    rcases (univ : Finset ι).eq_empty_or_nonempty with h0 | hu
    · rw [h0, vol, prod_empty]
      exact (prime_one p).le
    have ht := hL.subset univ
    rwa [joint_const _ hu] at ht
  intro F E he hg
  refine (lengths h hn hi L hL.lower hL.upper hf F E he hg).trans_eq ?_
  rw [scale_const hH (NeZero.pos p)] at hopt
  rw [card_box, Nat.cast_prod]
  exact congrArg (B * ·) hopt

end Sparse

end BeyondBox
