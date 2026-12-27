module

public import BeyondBox.PowerProbability.AbsoluteGame

/-!
# Interleaving the explicit single-stage strategies
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.PowerProbability

/-- A rule using only the current interval. The strategies in the sparse
game have the stronger property that every point surviving the game is good. -/
def rule (f : Turn → ℝ) : Strategy :=
  fun n turns => f (turns (Fin.last n))

def Guards (E : Set ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1/3 → ∃ f : Turn → ℝ, ∀ b, Legal β (rule f) b →
    ∀ x, (∀ n, |x - (b n).center| ≤ (b n).radius) → x ∈ E

theorem Guards.winning {E : Set ℝ} (h : Guards E) : AbsoluteWinning E := by
  intro β hβ hβ'
  obtain ⟨f,hf⟩ := h β hβ hβ'
  refine ⟨rule f, fun b hb => ?_⟩
  obtain ⟨x, hx⟩ := hb.point
  exact ⟨x, hf b hb x hx, hx⟩

variable {β : ℝ} {b : ℕ → Turn} {A : Strategy}

theorem Legal.nested_le (hb : Legal β A b) {m n : ℕ} (hmn : m ≤ n) :
    |(b n).center - (b m).center| + (b n).radius ≤ (b m).radius := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    linarith [hb.nested n, abs_sub_le (b (n+1)).center (b n).center (b m).center]

theorem Legal.lower_add (hβ : 0 < β) (hb : Legal β A b) (n h : ℕ) :
    β^h * (b n).radius ≤ (b (n+h)).radius := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hβ.le).trans (hb.lower _)

theorem Legal.avoid_later (hβ : 0 < β) (hβ' : β < 1/3)
    (hb : Legal β A b) (n : ℕ) {h : ℕ} (hh : 0 < h) :
    β^h * (b n).radius + (b (n+h)).radius <
      |(b (n+h)).center - response A b n| := by
  have ht : β^h ≤ β := by
    calc
      _ ≤ β^1 := pow_le_pow_of_le_one hβ.le (by linarith) hh
      _ = _ := pow_one _
  have he := abs_sub_le (b (n+1)).center (b (n+h)).center (response A b n)
  rw [abs_sub_comm (b (n+1)).center (b (n+h)).center] at he
  linarith [hb.disjoint n, mul_le_mul_of_nonneg_right ht (hb.positive n).le,
    hb.nested_le (Nat.add_le_add_left hh n)]

/-- Play one of the explicit rules on each residue class of turns.
The `h`-turn game has parameter `β^h` and each actual deletion contains
the smaller one that its rule needs. -/
theorem interleave {h : ℕ} (hh : 0 < h) (E : Fin h → Set ℝ)
    (he : ∀ r, Guards (E r)) : AbsoluteWinning (⋂ r, E r) := by
  intro β hβ hβ'
  have hu : β^h < 1/3 := by
    have ht := pow_le_pow_of_le_one hβ.le (by linarith : β ≤ 1)
      (show 1 ≤ h from hh)
    rw [pow_one] at ht
    exact ht.trans_lt hβ'
  choose f hf using fun r => he r (β^h) (pow_pos hβ _) hu
  let i := fun n : ℕ => (⟨n % h, Nat.mod_lt n hh⟩ : Fin h)
  let A : Strategy := fun n turns => f (i n) (turns (Fin.last n))
  refine ⟨A, fun b hb => ?_⟩
  obtain ⟨x,hx⟩ := hb.point
  refine ⟨x, Set.mem_iInter.mpr fun r => ?_, hx⟩
  let t := fun n : ℕ => h*n+r.val
  refine hf r (fun n => b (t n)) ?_ x (fun n => hx (t n))
  have ht (n : ℕ) : t (n+1) = t n + h := by unfold t; ring
  have hi (n : ℕ) : i (t n) = r := by
    apply Fin.ext
    change (h*n+r.val) % h = r.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  refine ⟨fun n => hb.positive _, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [ht]
    exact hb.lower_add hβ _ _
  · rw [ht]
    exact hb.nested_le (Nat.le_add_right _ _)
  · change β^h * (b (t n)).radius + (b (t (n+1))).radius <
      |(b (t (n+1))).center - f r (b (t n))|
    rw [ht, ← hi n]
    exact hb.avoid_later hβ hβ' _ hh

end BeyondBox.PowerProbability
