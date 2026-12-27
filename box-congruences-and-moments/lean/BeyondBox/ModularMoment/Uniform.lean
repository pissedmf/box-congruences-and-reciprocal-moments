module

public import BeyondBox.ModularMoment.Completion
public import BeyondBox.ModularMoment.Scale
public import BeyondBox.ModularMoment.Lower
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The degree-sensitive weighted mean value theorem
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.MomentGeometry
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {t p : ℕ} {ε C₀ : ℝ} {k : Fin t → ℕ}
  {admissible : ℕ → ℕ → Prop}

/-- The output of the geometric counting argument. The extra condition
on the pair of scales allows the smaller comparison in characteristic zero. -/
def Packing (k : Fin t → ℕ) (admissible : ℕ → ℕ → Prop) (ε C₀ : ℝ) : Prop :=
  ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    A.Nonempty → ((A+A).card : ℝ) ≤ C₀ * A.card → admissible A.card p →
    ∃ pick, Counts pick (fun x : Fin (∑ j, k j) → A =>
      fun j => ∑ i, (x i : ZMod p) ^ k j)
      (D * (A.card : ℝ) ^ ε * ∏ j, max 1 ((A.card : ℝ) ^ k j / p)) C

/-- The same constant works for every moment order. The subtraction
in the exponent of the cardinality is truncated at zero. -/
def Estimate (k : Fin t → ℕ) (admissible : ℕ → ℕ → Prop) (ε C₀ L : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    A.Nonempty → ((A+A).card : ℝ) ≤ C₀ * A.card → admissible A.card p →
    ∀ (w : A → ℂ) (s : ℕ),
      moment k (fun x : A => (x : ZMod p)) w s ≤
        L * (A.card : ℝ)^ε * loss k A.card p *
          (A.card : ℝ)^(s - ∑ j, k j) * mass univ w ^ s

theorem weighted (he : 0 < ε) (h : Packing k admissible ε C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ Estimate k admissible ε C₀ L := by
  obtain ⟨D,C,hD,hC,h⟩ := h
  let K := ∑ j, k j
  let L := ((2:ℝ)^K)^2 * (D*C)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_mul_of_one_le_of_one_le hD hC)
  refine ⟨L,hL,?_⟩
  intro p hp A ha hd had w s
  obtain ⟨pick,hh⟩ := h p A ha hd had
  have hn : 1 ≤ (A.card:ℝ)^ε := Real.one_le_rpow (Nat.one_le_cast.mpr ha.card_pos) he.le
  have hb := one_le_loss k A.card p
  have hB := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hn) hb
  have ht : moment k (fun x : A => (x : ZMod p)) w K ≤
      L * (A.card : ℝ)^ε * loss k A.card p * mass univ w ^ K := by
    rw [moment_eq_profile]
    refine (counts_energy hh (zero_le_one.trans hB) (zero_le_one.trans hC) w).trans_eq ?_
    rw [Fintype.card_fin]
    unfold L K loss
    ring
  have hu := all_orders _ _ _ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hL hn) hb) ht s
  rwa [Fintype.card_coe] at hu

variable {α : Type*} [Fintype α] {L : ℝ} [Fact p.Prime]

/-- Reindex the estimate by any finite list of distinct sites. -/
theorem Estimate.list (h : Estimate k admissible ε C₀ L)
    (a : α → ZMod p) (ha : Function.Injective a)
    (hn : 0 < Fintype.card α)
    (hd : (((univ.image a + univ.image a).card) : ℝ) ≤ C₀ * Fintype.card α)
    (had : admissible (Fintype.card α) p) (w : α → ℂ) (s : ℕ) :
    moment k a w s ≤ L * (Fintype.card α : ℝ)^ε * loss k (Fintype.card α) p *
      (Fintype.card α : ℝ)^(s - ∑ j, k j) * mass univ w ^ s := by
  let A := univ.image a
  have hc : A.card = Fintype.card α := (card_image_of_injective _ ha).trans card_univ
  have hn' : A.Nonempty := card_pos.mp (hc.symm ▸ hn)
  let e : α ≃ A := Equiv.ofBijective
    (fun x => ⟨a x, mem_image_of_mem _ (mem_univ x)⟩)
    ⟨fun x y he => ha (congrArg Subtype.val he), by
      rintro ⟨y,hy⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact ⟨x,rfl⟩⟩
  let v (y : A) := w (e.symm y)
  have hv : mass univ w = mass univ v := by
    exact Fintype.sum_equiv e _ _ fun x => by simp [v]
  have hu (u : Fin t → ZMod p) :
      polyWave k a w u = polyWave k (fun y : A => y.val) v u := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [v,e.symm_apply_apply]
    rfl
  have hb := h p A hn' (by rw [hc]; exact hd) (by rw [hc]; exact had) v s
  rw [hc] at hb
  simp only [moment,hu,hv]
  exact hb

end BeyondBox.ModularMoment
