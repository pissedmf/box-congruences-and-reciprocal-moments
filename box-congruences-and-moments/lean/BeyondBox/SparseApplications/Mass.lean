module

public import BeyondBox.SparseApplications.Repeated
public import BeyondBox.SparseApplications.Amplify

/-!
# Point masses and doubling of the support of the measured grid
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

open scoped Pointwise

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {W D : J → Type*} [∀ j, Fintype (W j)] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {Λ : Finset (J → ℕ)} {p : ℕ} [Fact p.Prime]

theorem product_doubling {S : Sets W p} (K : J → ℝ)
    (h : ∀ j, ((S j + S j).card : ℝ) ≤ K j * (S j).card) :
    ((Fintype.piFinset S + Fintype.piFinset S).card : ℝ) ≤
      (∏ j, K j) * (Fintype.piFinset S).card := by
  have hsub : Fintype.piFinset S + Fintype.piFinset S ⊆
      Fintype.piFinset (fun j => S j + S j) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact Fintype.mem_piFinset.mpr fun j => mem_add.mpr
      ⟨x j,Fintype.mem_piFinset.mp hx j,y j,Fintype.mem_piFinset.mp hy j,rfl⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h i)

omit [∀ j, Fintype (W j)] [Fact p.Prime] in
theorem nonempty {S : Sets W p} (h : ∀ j, (S j).Nonempty) :
    (Fintype.piFinset S).Nonempty := by
  choose x hx using h
  exact ⟨x,Fintype.mem_piFinset.mpr hx⟩

def support (s : ∀ j, Widths (D j)) (a : Maps D W p) (b : Values W p) : Sets W p :=
  fun j => (s j).grid.image fun x => a j x + b j

theorem support_mem {s : ∀ j, Widths (D j)} (a : Maps D W p) (b : Values W p)
    {x : Digits D} (hx : x ∈ productGrid s) :
    observe a b x ∈ Fintype.piFinset (support s a b) :=
  Fintype.mem_piFinset.mpr fun j => mem_image_of_mem _ (Fintype.mem_piFinset.mp hx j)

def doubling (D : J → Type*) [∀ j, Fintype (D j)] : ℝ :=
  ∏ j, (2 : ℝ)^Fintype.card (D j)

theorem digit_doubling (s : ∀ j, Widths (D j)) (a : Maps D W p) (b : Values W p) :
    let S := Fintype.piFinset (support s a b)
    ((S + S).card : ℝ) ≤ doubling D * S.card := by
  apply product_doubling (fun j => 2^Fintype.card (D j))
  intro j
  unfold support
  exact_mod_cast image_doubling (s j) (a j) (b j)

theorem digit_mass (L : Layout ι W Λ) {s : ∀ j, Widths (D j)} (a : Maps D W p)
    (b : Values W p) (θ : J → ℝ) {E : Finset (Digits D)} (he : E ⊆ productGrid s) :
    BeyondBox.Grid.Mass (L.read ∘ observe a b ∘ (Subtype.val : E → Digits D))
      (flatProduct s a θ) := by
  let _ : DecidableEq (Values W p) := Classical.typeDecidableEq _
  have hm : BeyondBox.Grid.Mass (observe a b ∘ (Subtype.val : E → Digits D))
      (flatProduct s a θ) := by
    intro y
    let T (j : J) := slice (s j).grid (a j) ⊥ (y j - b j)
    have ht (j) : ((T j).card : ℝ) ≤ phi (s j).grid (a j) (θ j) := by
      simpa [T,Lattice.charge] using slice_le (s j).grid (a j) (θ j) ⊥ (y j - b j)
    refine le_trans (b := ((Fintype.piFinset T).card : ℝ)) (Nat.cast_le.mpr ?_) ?_
    · refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro x hx
      have hxy : observe a b x.val = y := (mem_filter.mp hx).2
      apply Fintype.mem_piFinset.mpr
      intro j
      refine mem_slice.mpr ⟨Fintype.mem_piFinset.mp (he x.property) j,?_⟩
      have h : a j (x.val j) = y j - b j := eq_sub_of_add_eq (congrFun hxy j)
      simp [h]
    rw [Fintype.card_piFinset,Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => ht j)
  exact mass_of_imp hm (zero_le_one.trans (flat_one s a θ)) id Function.injective_id
    (fun _ _ h => read_injective L h)

end Weighted

end BeyondBox.SparseApplications
