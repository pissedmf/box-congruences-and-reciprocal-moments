module

public import BeyondBox.MarkedComparison.Lists

/-!
# Primary and reserve searches on labelled tuples including the modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

namespace Layout

variable {κ : Type*} [Fintype κ] [Nonempty κ] (D : Layout κ)

open Slot

/-- Coordinate none denotes the modulus. It never occurs among the searches. -/
def search (K : ℕ) : Search (Option κ) where
  k := K
  lists := Slot.all κ
  coord := fun l => some (decode l).2.1
  indices := fun l => D.indices (decode l)
  band := fun _ => dyadicBand D.Y
  prime := fun _ _ _ _ _ hp => band_prime hp
  disjoint := by
    intro l hl j hj m hm i hi he hd
    apply band_disjoint
    intro e
    subst i
    have h := D.index_slot (Option.some.inj he) hj hi
    have hlm := (code_decode hl).symm.trans ((congrArg (Slot.code (κ := κ)) h).trans (code_decode hm))
    exact hd.elim (fun h => h hlm) (fun h => h rfl)

theorem excludes_modulus {K : ℕ} (l : ℕ) : (D.search K).coord l ≠ none := by
  simp [search]

/-- Occupation is tested on the original coordinates. -/
def observed (x : Option κ → ℕ) (s : Slot κ) :=
  occupied (D.indices s) (dyadicBand D.Y) (x (some s.2.1))

theorem failed {K : ℕ} (b : Bool) (x : Option κ → ℕ) :
    (D.search K).failed (block κ b) x ↔
      ∀ i : κ, ∀ r : Fin 4, (D.observed x (b,i,r)).card < K := by
  constructor
  · intro h i r
    have hv := h _ (mem_block.mpr ⟨i,r,rfl⟩)
    simp only [Search.pass,search,decode_code,not_le] at hv
    exact hv
  · intro h l hl
    obtain ⟨i,r,rfl⟩ := mem_block.mp hl
    simp only [Search.pass,search,decode_code,not_le]
    exact h i r

theorem failed_both {K : ℕ} (x : Option κ → ℕ) :
    (D.search K).failed (D.search K).lists x ↔
      ∀ b : Bool, ∀ i : κ, ∀ r : Fin 4, (D.observed x (b,i,r)).card < K := by
  simp only [← D.failed]
  change (D.search K).failed (Slot.all κ) x ↔ _
  rw [all_eq]
  constructor
  · intro h b l hl
    cases b
    · exact h l (mem_union_left _ hl)
    · exact h l (mem_union_right _ hl)
  · intro h l hl
    exact (mem_union.mp hl).elim (h false l) (h true l)

theorem count_tags (K : ℕ) :
    (D.search K).tags.card ≤ 8 * Fintype.card κ * D.cap ^ K := by
  have he : (D.search K).lists.card = 8 * Fintype.card κ := all_card
  rw [← he]
  exact (D.search K).tag_count fun _ _ =>
    (card_le_card (filter_subset _ _)).trans_eq (card_range D.cap)

variable {K : ℕ} {t : Tag} {ι : Type*} (A : (D.search K).Labels t ι)

theorem bands_eq : A.bands = fun i => dyadicBand D.Y (A.index i) := rfl

theorem band_index (i : ι) :
    A.index i % 4 = (decode (κ := κ) t.1).2.2.val ∧
      D.lower (decode t.1) ≤ (2:ℝ)^(A.index i) ∧
      (2:ℝ)^(A.index i + 1) ≤ D.upper (decode t.1) :=
  (mem_filter.mp (A.index_mem i)).2

theorem above {w : ℕ} (hw : ∀ s, Real.log w ≤ D.lower s) (i : ι)
    (q : ℕ) (hq : q ∈ A.bands i) : w < q :=
  band_lower (show q ∈ dyadicBand D.Y (A.index i) from hq) ((hw _).trans (D.band_index A i).2.1)

end Layout

end BeyondBox.MarkedComparison
