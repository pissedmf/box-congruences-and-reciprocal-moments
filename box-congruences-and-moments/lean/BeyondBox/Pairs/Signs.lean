module

public import BeyondBox.Pairs.Cube

/-!
# Exceptional signs form an antichain after flipping negative coordinates
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phase (t : ι → ℝ) (s : Finset ι) := ∑ i, sign s i * t i

def orient (t : ι → ℝ) (s : Finset ι) :=
  univ.filter (fun i => if 0 ≤ t i then i ∈ s else i ∉ s)

theorem undo (t : ι → ℝ) (s : Finset ι) : orient t (orient t s) = s := by
  ext i
  by_cases h : 0 ≤ t i <;> simp [orient,h]

theorem oriented (t : ι → ℝ) (s : Finset ι) :
    phase (fun i => |t i|) (orient t s) = phase t s := by
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ≤ t i
  · simp [orient,sign,h,abs_of_nonneg h]
  by_cases hi : i ∈ s <;> simp [orient,sign,h,hi,abs_of_neg (lt_of_not_ge h)]

theorem separated {s v : Finset ι} (h : s ⊂ v) {x : ι → ℝ} {b : ℝ}
    (hp : 0 ≤ b) (h₁ : ∀ i, b < x i) : 2*b < phase x v - phase x s := by
  rw [phase,phase,← sum_sub_distrib]
  obtain ⟨j,hj,hs⟩ := exists_of_ssubset h
  have ht : 2*b < sign v j * x j - sign s j * x j := by
    simp only [sign,ite_eq_left hj,ite_eq_right hs]
    linarith [h₁ j]
  refine ht.trans_le (single_le_sum (s := univ) (f := fun i => sign v i * x i - sign s i * x i) ?_ (mem_univ j))
  intro i _
  by_cases hi : i ∈ s
  · simp [sign,h.1 hi,hi]
  by_cases hv : i ∈ v
  · simp only [sign,ite_eq_right hi,ite_eq_left hv]
    linarith [h₁ i]
  simp [sign,hi,hv]

theorem by_antichain (t : ι → ℝ) (S : Finset (Finset ι)) {b : ℝ}
    (hp : 0 ≤ b) (h₁ : ∀ i, b < |t i|) (h : ∀ s ∈ S, |phase t s| ≤ b) :
    S.card ≤ (Fintype.card ι).choose (Fintype.card ι / 2) := by
  have hinj : Function.Injective (orient t) := Function.LeftInverse.injective (undo t)
  rw [← card_image_of_injective S hinj]
  apply IsAntichain.sperner
  rintro a ha d hd hn hle
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  have he := separated (Finset.ssubset_iff_subset_ne.mpr ⟨hle,hn⟩) hp h₁
  rw [oriented,oriented] at he
  linarith [(abs_le.mp (h _ hw)).2,(abs_le.mp (h _ hu)).1]

end BeyondBox.Pairs
