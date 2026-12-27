module

public import BeyondBox.ModularMoment.Uniform

/-!
# Sharpness inside the small-doubling class
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {p N t : ℕ} [Fact p.Prime]

theorem interval_injective (h : N ≤ p) : Function.Injective (interval p N) := by
  intro x y he
  simp only [interval, Nat.cast_add, Nat.cast_one, add_left_inj] at he
  have e := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (x.isLt.trans_le h), ZMod.val_natCast_of_lt (y.isLt.trans_le h)] at e
  exact Fin.ext e

theorem interval_doubling (p N : ℕ) :
    (univ.image (interval p N) + univ.image (interval p N)).card ≤ 2*N := by
  let T := (range (2*N)).image (fun z : ℕ => (z : ZMod p) + 2)
  have hs : univ.image (interval p N) + univ.image (interval p N) ⊆ T := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨i.val+j.val,mem_range.mpr (by omega),?_⟩
    simp only [interval,Nat.cast_add,Nat.cast_one]
    ring
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_range _))

theorem interval_sharp {ε L : ℝ} {k : Fin t → ℕ}
    (h : Estimate k (fun _ _ => True) ε 2 L)
    (hn : 0 < N) (hp : N ≤ p) (s : ℕ) (hs : ∑ j, k j ≤ s) :
    let M := moment k (interval p N) (fun _ => 1) s
    (N:ℝ)^(2*s - ∑ j, k j) * loss k N p ≤ (s+1:ℝ)^t * M ∧
    M ≤ L * (N:ℝ)^ε * loss k N p * (N:ℝ)^(2*s - ∑ j, k j) := by
  refine ⟨interval_lower k hn (by omega),?_⟩
  have hb := h.list (interval p N) (interval_injective hp) (by simpa using hn)
    (by rw [Fintype.card_fin]; exact_mod_cast interval_doubling p N)
    trivial (fun _ => 1) s
  simp [mass] at hb
  refine hb.trans_eq ?_
  rw [mul_assoc _ ((N:ℝ)^_) _, ← pow_add,
    show (s - ∑ j, k j) + s = 2*s - ∑ j, k j by omega]

end BeyondBox.ModularMoment
