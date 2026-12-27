module

public import BeyondBox.LocalAssembly.Setup

/-!
# Verifying every interval and occupancy condition of the second sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.MarkedComparison
open BeyondBox.MarkedThreshold BeyondBox.TupleBudgets Real Filter

variable {ι : Type*} [Fintype ι] {Q X K : ℕ} {I : ι → Segment} {M α : ι → ℝ}
  {D L η ρ : ℝ} {s : ℤ}

omit [Fintype ι] in
theorem entry_lists (Q : ℕ) (I : ι → Segment) (B : Layout ι) (L : ℝ) (l j : Option ι) :
    (entry (sieve Q I B L l) j).L = lists B (swap l j) := by
  cases j with
  | none => simp only [swap, Equiv.swap_apply_left]; rfl
  | some i => rfl

namespace Setup

variable (z : Setup Q X I M α s D L ρ η)
include z

theorem support : Support (ambient Q I) s X L :=
  ⟨z.e.positive, z.e.logLower, z.e.logUpper, z.e.product z.h z.hl,
    fun x hx => (z.e.shifted_log z.h z.hl x hx).1,
    fun x hx => (z.e.shifted_log z.h z.hl x hx).2⟩

theorem others (i : Option ι) :
    Other (plan Q I (layout X L ρ η α) L false i) L η := by
  refine ⟨rfl, rfl, rfl, ?_, fun j hj => (z.all_span i j hj).1, ?_⟩
  · rw [plan_width z.h.modulus]
    exact z.wide.count _
  cases i with
  | none => exact Or.inl rfl
  | some i =>
    refine Or.inr ⟨L^(α i-η), one_le_rpow z.one (by linarith [z.gaps i, z.pos, z.rho]),
      (rpow_le_rpow_of_exponent_le z.one (show α i-η ≤ 1 by linarith [z.pos,z.bound i])).trans_eq
        (rpow_one L), fun j hj => (z.span i j hj).2, ?_⟩
    rw [plan_width z.h.modulus, ← Real.rpow_add z.positive, sub_add_cancel]
    exact z.wide.side z.h z.hl i

theorem full_product : (∏ i, right Q I i) ≤ X := (z.e.cartesian z.h z.hl).size

theorem right_pos (i : Option ι) : 1 ≤ right Q I i := by
  have h := z.wide.count i
  cases i with
  | none =>
    simp only [right]
    have := z.h.modulus
    omega
  | some i =>
    change (1:ℝ) ≤ (upper I i:ℝ) - lower I i at h
    change 1 ≤ upper I i
    exact Nat.one_le_cast.mp (show 1 ≤ (upper I i:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (lower I i)])

theorem remaining_products (l : Option ι) (y : ι → ℕ)
    (hy : ∀ i, y i ∈ Ico ((sieve Q I (layout X L ρ η α) L l).rest i).a
      ((sieve Q I (layout X L ρ η α) L l).rest i).b) :
    0 < ∏ i, y i ∧ (∏ i, y i) ≤ X := by
  have hy' (i : ι) : 0 < y i ∧ y i ≤ right Q I (swap l (some i)) := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp (hy i)
    change left Q I (swap l (some i)) + 1 ≤ y i at ha
    change y i < right Q I (swap l (some i)) + 1 at hb
    omega
  refine ⟨prod_pos fun i _ => (hy' i).1, ?_⟩
  have he := Equiv.prod_comp (swap l) (right Q I)
  rw [Fintype.prod_option] at he
  calc
    ∏ i, y i ≤ ∏ i, right Q I (swap l (some i)) :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => (hy' i).2)
    _ ≤ right Q I (swap l none) * ∏ i, right Q I (swap l (some i)) :=
      Nat.le_mul_of_pos_left _ (z.right_pos _)
    _ = ∏ i, right Q I i := he
    _ ≤ X := z.full_product

theorem geometry : ∃ l, Geometry (sieve Q I (layout X L ρ η α) L l)
    L (divisor (Fintype.card ι)) η X := by
  obtain ⟨l,hl⟩ := z.wide.dominant z.h z.hl
  refine ⟨l, ⟨rfl, rfl, rfl, fun j hj => (z.all_span l j hj).1,
    fun j hj => (z.all_span l j hj).2, ?_, ?_⟩,
    fun i => z.others (swap l (some i)), z.remaining_products l⟩
  · change 0 < SieveBox.width (plan Q I _ L true l)
    rw [plan_width z.h.modulus]
    exact zero_lt_one.trans_le (z.wide.count l)
  · change _ ≤ log (SieveBox.width (plan Q I _ L true l))
    rw [plan_width z.h.modulus]
    exact hl

variable [Nonempty ι]

def witness (l : Option ι) : Witness (sieve Q I (layout X L ρ η α) L l) L η := by
  let i := Classical.arbitrary ι
  exact ⟨layout X L ρ η α, i, (swap l).symm (some i), α i,
    fun r => by rw [entry_lists, Equiv.apply_symm_apply]; rfl,
    by linarith [z.gaps i,z.rho], rfl, rfl, z.cap (true,i,0)⟩

end Setup

theorem both_bound (α : ι → ℝ) [Nonempty ι] (D ρ : ℝ) (hs : s ≠ 0) (P : ProductInput)
    (hK : 0 < K) (hη : 0 < η) (hη' : η < 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q X : ℕ} {I : ι → Segment} {M : ι → ℝ},
      Setup Q X I M α s D L ρ η →
      (∑ t ∈ bothMiss Q I (layout X L ρ η α) K, (μ s t + ν s t)) ≤
        exp (3*L/4) + (2:ℝ)^Fintype.card ι * (Q * realVolume I) *
          primaryRate K α ρ η L * L^(-(η/2)) := by
  filter_upwards [double_eventually ι P hs hK (divisor_pos (Fintype.card ι)) hη
    (by linarith)] with L hd
  intro Q X I M z
  obtain ⟨l, h⟩ := z.geometry
  obtain ⟨hl, ho⟩ := sieve_fails (I := I) z.h.modulus (layout X L ρ η α)
    z.e.positive z.high hK L l
  have hb := hd z.support _ l _ h (z.witness l) hl ho
  rw [sieve_share _ _ _ _ _ hK, z.fair] at hb
  have hp := z.positive
  have hn := (failureRate_mem K (fun i => bandSizes L ρ η (α i))).1
  exact hb.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (size_upper z.h.modulus _ _ _ z.wide.realWidth) hn) (by positivity)) _)

end BeyondBox.LocalAssembly
