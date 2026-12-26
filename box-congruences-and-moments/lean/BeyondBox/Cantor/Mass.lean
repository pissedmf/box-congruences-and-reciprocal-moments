module

public import BeyondBox.Cantor.Address

/-!
# Outer measure of address sets, using no measurability assumption on the target
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory

theorem finite_unit : volume unit ≠ ⊤ := by simp [unit,Real.volume_Ico]

theorem finite {E : Set ℝ} (h : E ⊆ unit) : volume E ≠ ⊤ := measure_ne_top_of_subset h finite_unit

theorem cost {ι : Type*} (S : Finset ι) {E : Set ℝ} (T : ι → Set ℝ) (_he : E ⊆ unit)
    (h : ∀ x ∈ E, ∃ i ∈ S, x ∈ T i) (ht : ∀ i ∈ S, volume.real (E ∩ T i) ≤ Z) :
    volume.real E ≤ S.card*Z := by
  let U := fun i => E ∩ T i
  have hs : E = ⋃ i ∈ S, U i := by
    ext x
    simp only [Set.mem_iUnion,U,Set.mem_inter_iff]
    exact ⟨fun hx => by obtain ⟨i,hi,hx'⟩ := h _ hx; exact ⟨i,hi,hx,hx'⟩,
      fun ⟨_,_,hx,_⟩ => hx⟩
  exact (congrArg volume.real hs).le.trans ((measureReal_biUnion_finset_le _ _).trans
    (by rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ ht))

namespace Level
variable (s : Level) {E : Set ℝ}

def active (E : Set ℝ) := (range s.size).filter fun i => ∃ x ∈ E, s.slot x = i

theorem at_slot (he : E ⊆ unit) (hx : x ∈ E) : s.slot x ∈ s.active E :=
  mem_filter.mpr ⟨mem_range.mpr (s.slot_lt (he hx)),x,hx,rfl⟩

theorem per_slot (he : E ⊆ unit) (i : ℕ) :
    volume.real (E ∩ {x | s.slot x = i}) ≤ 1/s.size := by
  have hp : 0 < (s.size:ℝ) := by exact_mod_cast s.hp
  have hc : E ∩ {x | s.slot x = i} ⊆ Set.Ico ((i:ℝ)/s.size) ((i+1:ℝ)/s.size) := by
    rintro x ⟨hx,rfl⟩
    rw [Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp]
    exact ⟨Nat.floor_le (mul_nonneg (he hx).1 hp.le),Nat.lt_floor_add_one _⟩
  refine (measureReal_mono hc).trans ?_
  rw [Real.volume_real_Ico,← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]

theorem bound (he : E ⊆ unit) :
    volume.real E ≤ ((s.active E).card:ℝ)/s.size := by
  have ht := cost (s.active E) (fun i => {x | s.slot x = i}) he
    (fun x hx => ⟨_,s.at_slot he hx,rfl⟩) (fun i _ => s.per_slot he i)
  rwa [← mul_div_assoc,mul_one] at ht

end Level

end Cantor

end Correlation

end BeyondBox.Pairs
