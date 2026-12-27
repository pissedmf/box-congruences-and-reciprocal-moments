module

public import BeyondBox.GranvilleTwists.Distinct
public import BeyondBox.GranvilleTwists.Kernel
public import BeyondBox.RadicalBound.Truncate

/-!
# Pass the radical estimates through finite restrictions
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.GranvilleCount BeyondBox.RadicalBound
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A G : Type*} {j n : ℕ} {H : A → ℝ} {F : A → ℤ}

def window (S : ℝ → Finset A) (H : A → ℝ) (F : A → ℤ) (T : ℝ) : Finset A :=
  (S T).filter (small H (squarePart ∘ F) T)

/-- No size restriction is needed on the subset of allowed kernels.
Both tails are bounded by the original unrestricted estimates. -/
theorem discard (hj : 0 < j) (hj' : j ≤ 2) (hn : 2 * j < n)
    (hd : Density H (fun x ↦ (F x).natAbs) n j)
    (hp : Pointwise H (fun x ↦ (F x).natAbs) n j)
    (g : Growth H (fun x ↦ (F x).natAbs) n) (S : ℝ → Finset A)
    (hS : ∀ᶠ T : ℝ in atTop, ∀ x ∈ S T, ((kernel (F x)).natAbs : ℝ) ≤ T ^ n) :
    Saved j (fun T ↦ ((S T \ window S H F T).card : ℝ)) := by
  obtain ⟨⟨a, C, ha, hC, h₁⟩, ⟨b, D, hb, hD, h₂⟩⟩ :=
    hd.truncate (kernel := fun x ↦ (kernel (F x)).natAbs) (m := squarePart ∘ F)
      hp g (fun x ↦ natAbs_decomp (F x)) hj hj' hn
  let P := fun T : ℝ ↦ T ^ (1 + 1/400 : ℝ)
  let X := fun T ↦ (S T).filter (fun x ↦ P T < H x)
  let Y := fun T ↦ (S T).filter (fun x ↦ H x ≤ P T ∧ T ^ (1/100:ℝ) < (squarePart (F x) : ℝ))
  have hX : Saved j (fun T ↦ ((X T).card : ℝ)) := by
    refine ⟨a, C, ha, hC, ?_⟩
    filter_upwards [hS, eventually_ge_atTop (1:ℝ)] with T hs hT
    refine h₁ T hT (X T) ?_
    intro x hx
    obtain ⟨hx, hh⟩ := mem_filter.mp hx
    exact ⟨hh, by simpa only [Real.rpow_natCast] using hs x hx⟩
  have hY : Saved j (fun T ↦ ((Y T).card : ℝ)) := by
    refine ⟨b, D, hb, hD, ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    exact h₂ T hT (Y T) fun _ hx ↦ (mem_filter.mp hx).2
  refine (hX.add hY).mono (Eventually.of_forall fun T ↦ ?_)
  have hsub : S T \ window S H F T ⊆ X T ∪ Y T := by
    intro x hx
    obtain ⟨hs, hx⟩ := mem_sdiff.mp hx
    rcases lt_or_ge (P T) (H x) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, h,
        lt_of_not_ge fun hm ↦ hx (mem_filter.mpr ⟨hs, h, hm⟩)⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-- An estimate for arbitrary sets of ordered pairs with the indicated
height and square-part cutoffs. -/
def CollisionBound (j : ℕ) (H : A → ℝ) (F : A → ℤ)
    (M : Symmetries A G (kernel ∘ F)) : Prop :=
  Saving j (fun T z ↦ M.collision z ∧ small H (squarePart ∘ F) T z.1 ∧
    small H (squarePart ∘ F) T z.2)

theorem CollisionBound.saved {M : Symmetries A G (kernel ∘ F)}
    (h : CollisionBound j H F M) (S : ℝ → Finset A) :
    Saved j (fun T ↦ ((M.pairs (window S H F T)).card : ℝ)) := by
  obtain ⟨a, C, ha, hC, h⟩ := h
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  apply h T hT
  intro z hz
  obtain ⟨hw, hc⟩ := mem_filter.mp hz
  obtain ⟨hx, hy⟩ := mem_product.mp hw
  exact ⟨hc, (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩

theorem asymptotic_of_collision [Fintype G] [Nonempty G]
    (M : Symmetries A G (kernel ∘ F)) (hj : 0 < j) (hj' : j ≤ 2) (hn : 2 * j < n)
    (hd : Density H (fun x ↦ (F x).natAbs) n j)
    (hp : Pointwise H (fun x ↦ (F x).natAbs) n j)
    (g : Growth H (fun x ↦ (F x).natAbs) n)
    (S : ℝ → Finset A) (Sol R : ℤ → Prop) (aff : A → Prop) (B : Finset A)
    (haff : ∀ x, ¬ aff x → x ∈ B)
    (hSol : ∀ d, Sol d ↔ ∃ x, aff x ∧ kernel (F x) = d)
    (hS : ∀ᶠ T : ℝ in atTop, ∀ x, x ∈ S T ↔
      R (kernel (F x)) ∧ ((kernel (F x)).natAbs : ℝ) ≤ T^n)
    (hc : CollisionBound j H F M)
    {c : ℝ} (hcount : PowerSaving j (fun T ↦ ((S T).card : ℝ)) c) :
    MainTerm (count Sol R) (c / Fintype.card G) ((j:ℝ) / n) := by
  refine M.asymptotic hj (by omega : 0 < n) S (window S H F) Sol R aff B haff hSol hS
    (fun _ ↦ filter_subset _ _) (discard hj hj' hn hd hp g S ?_) (hc.saved S) hcount
  filter_upwards [hS] with T hs
  exact fun x hx ↦ ((hs x).mp hx).2

end BeyondBox.GranvilleTwists
