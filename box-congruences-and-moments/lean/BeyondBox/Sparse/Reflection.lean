module

public import BeyondBox.Sparse.Endpoint

/-!
# Specialization of flat counts

Preserving inequalities between distinct measured outputs suffices.
No preservation of positive-dimensional affine incidences is required.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Sparse

variable {q : ℕ} [Fact q.Prime] {κ α W : Type*} [Fintype κ] [AddCommGroup W] [Finite W]

theorem subgroup_lower {T : AddSubgroup (κ → ZMod q)} (ht : T ≠ ⊥) : q ≤ Nat.card T := by
  obtain ⟨J,hj,he⟩ := Pivots.pivot T
  have hn : J.Nonempty := by
    by_contra! h
    apply ht
    refine eq_bot_iff.mpr fun x hx => AddSubgroup.mem_bot.mpr (hj x hx ?_)
    simp [h]
  rw [he]
  exact Nat.le_self_pow hn.card_pos.ne' _

theorem phi_reflection (A : Finset α) (f : α → W) (g : α → κ → ZMod q) (t : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (ha : A.Nonempty) (hbig : (A.card : ℝ) ≤ (q : ℝ)^u)
    (ht : ∀ x ∈ A, ∀ y ∈ A, g x = g y → f x = f y) :
    phi A g u ≤ phi A f t := by
  obtain ⟨T,b,h⟩ := phi_attained A g u
  rw [h]
  by_cases hz : T = ⊥
  · subst T
    simp only [Lattice.charge, AddSubgroup.card_bot, Nat.cast_one, Real.one_rpow, div_one]
    rcases (slice A g ⊥ b).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simpa [he] using phi_nonneg A f t
    have hle := slice_le A f t ⊥ (f x)
    simp only [Lattice.charge, AddSubgroup.card_bot, Nat.cast_one, Real.one_rpow, div_one] at hle
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hle
    intro y hy
    have hy' := mem_slice.mp hy
    have hx' := mem_slice.mp hx
    refine mem_slice.mpr ⟨hy'.1, AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr ?_)⟩
    exact ht y hy'.1 x hx'.1 ((sub_eq_zero.mp (AddSubgroup.mem_bot.mp hy'.2)).trans
      (sub_eq_zero.mp (AddSubgroup.mem_bot.mp hx'.2)).symm)
  · refine le_trans ?_ (one_le_phi ha f t)
    rw [div_le_one (Lattice.charge_pos _ _)]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (hbig.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (subgroup_lower hz)) hu))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

/-- These are precisely the pair tests on each *entire* block. -/
def Reflects (s : ∀ i, Widths (D i)) (a : Maps D K p) (a' : Maps D K q) : Prop :=
  ∀ i, ∀ x ∈ (s i).grid, ∀ y ∈ (s i).grid, a' i x = a' i y → a i x = a i y

def uniform (d : ℕ) (_ : ι) : ℝ := 1 / (2 * (d : ℝ))

omit [DecidableEq ι] in
theorem uniform_feasible {Λ : Finset (ι → ℕ)} {d : ℕ} (hd : 0 < d)
    (hdg : ∀ e ∈ Λ, ∑ i, e i ≤ d) : Admissible Λ (uniform d) := by
  refine ⟨fun i => by unfold uniform; positivity, fun e he => ?_⟩
  have h : (∑ i, (e i : ℝ)) ≤ d := by exact_mod_cast hdg e he
  unfold uniform
  rw [← sum_mul, ← mul_div_assoc, mul_one, div_le_one (by positivity)]
  exact h.trans (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem reflected (s : ∀ i, Widths (D i)) {a : Maps D K p} {a' : Maps D K q}
    (h : Reflects s a a') {d : ℕ} (hbig : volumeOf s ≤ (q : ℝ)^(1 / (2 * (d : ℝ))))
    (θ : ι → ℝ) : flatProduct s a' (uniform d) ≤ flatProduct s a θ :=
  prod_le_prod₀ (fun _ _ => phi_nonneg _ _ _) fun i _ =>
    phi_reflection _ _ _ _ (by unfold uniform; positivity) (s i).grid_nonempty
      ((part_le s i).trans hbig) (h i)

end BeyondBox.Sparse
