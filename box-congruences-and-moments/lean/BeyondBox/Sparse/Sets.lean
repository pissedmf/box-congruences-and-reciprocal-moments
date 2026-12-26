module

public import BeyondBox.Sparse.Volume
public import BeyondBox.Sparse.Progressions

/-!
# Measured sets inside proper progressions

Use the Green–Ruzsa conclusion in each block. The rank and size
constants enter only in the front factor. No bound on the ratio of
the prime to the volume occurs in this step.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Sparse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

abbrev Sets (K : ι → Type*) (p : ℕ) := ∀ i, Finset (K i → ZMod p)

def size (S : Sets K p) : ℝ := ∏ i, ((S i).card : ℝ)

def shape (S : Sets K p) (θ : ι → ℝ) : ℝ := ∏ i, phi (S i) id (θ i)

/-- The independent structural input. This allows padding the rank by
additional digits of length one. -/
structure Enclosure (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (S : Sets K p) (C : ι → ℝ) where
  s : ∀ i, Widths (D i)
  a : Maps D K p
  b : Values K p
  proper : ∀ i, Set.InjOn (fun x => a i x + b i) (s i).grid
  contains : ∀ i, ∀ y ∈ S i, ∃ x ∈ (s i).grid, a i x + b i = y
  cost : ∀ i, ((s i).grid.card : ℝ) ≤ C i * (S i).card

def overhead (D : ι → Type*) [∀ i, Fintype (D i)] (C : ι → ℝ) (ε : ℝ) :=
  (∏ i, C i) ^ ε * ∏ i, Cut.overhead (Fintype.card (D i)) * C i

variable {S : Sets K p} {C : ι → ℝ} {F : Family K} {Λ : Finset (ι → ℕ)}
  {ε A : ℝ} {k : ℕ}

omit [∀ i, Fintype (K i)] in
theorem Enclosure.volume (h : Enclosure D S C) : volumeOf h.s ≤ (∏ i, C i) * size S := by
  rw [volume_eq, size, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h.cost i)

omit [DecidableEq ι] in
theorem Enclosure.flat (h : Enclosure D S C) (hs : ∀ i, (S i).Nonempty) (θ : ι → ℝ) :
    flatProduct h.s h.a θ ≤
      (∏ i, Cut.overhead (Fintype.card (D i)) * C i) * shape S θ := by
  rw [shape, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => phi_nonneg _ _ _) fun i _ =>
    progression_transfer _ _ (h.b i) (h.proper i) (hs i)
      (fun y hy => mem_image.mpr (h.contains i y hy)) (h.cost i) _

omit [∀ i, Fintype (K i)] in
theorem Enclosure.lift (h : Enclosure D S C)
    (E : Finset (Values K p)) (hs : E ⊆ Fintype.piFinset S) :
    ∃ E' : Finset (Digits D), E' ⊆ productGrid h.s ∧ E.card ≤ E'.card ∧
      ∀ x ∈ E', observe h.a h.b x ∈ E := by
  refine ⟨(productGrid h.s).filter (fun x => observe h.a h.b x ∈ E),
    filter_subset _ _, card_le_card_of_surjOn (observe h.a h.b) ?_,
    fun x hx => (mem_filter.mp hx).2⟩
  intro y hy
  choose x hx he using fun i => h.contains i (y i) (Fintype.mem_piFinset.mp (hs hy) i)
  have ho : observe h.a h.b x = y := funext he
  exact ⟨x,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx,ho.symm ▸ show y ∈ E from hy⟩,ho⟩

theorem sets (hA : 0 ≤ A) (he : 0 ≤ ε) (hc : ∀ i, 0 ≤ C i)
    (hb : GridEstimate D F Λ ε k A (fun _ _ => True))
    (h : Enclosure D S C) (hs : ∀ i, (S i).Nonempty)
    {R : ℕ → Values K p → Prop} (hR : F p R)
    (E : Finset (Values K p)) (hh : E ⊆ Fintype.piFinset S)
    (hr : ∀ y ∈ E, R k y) {θ : ι → ℝ} (ht : Admissible Λ θ) :
    (E.card : ℝ) ≤ (A * overhead D C ε) * size S ^ ε * shape S θ := by
  obtain ⟨X,hx,hxe,hx'⟩ := h.lift E hh
  have h₁ := hb p _ trivial h.a h.b R hR X hx (fun x hmem => hr _ (hx' x hmem)) θ ht
  have h₂ := Real.rpow_le_rpow (zero_le_one.trans (volume_pos h.s)) h.volume he
  have h₃ := h.flat hs θ
  have hp : 0 ≤ ∏ i, C i := prod_nonneg (fun i _ => hc i)
  have hq : 0 ≤ size S := by unfold size; positivity
  have hφ := zero_le_one.trans (flat_one h.s h.a θ)
  refine (Nat.cast_le.mpr hxe).trans (h₁.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left h₂ hA) h₃ hφ (by positivity)).trans_eq ?_))
  rw [Real.mul_rpow hp hq]
  unfold overhead
  ring

end BeyondBox.Sparse
