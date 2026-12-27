module

public import BeyondBox.TwistKummer.Main

/-!
# A weak uncut count sufficient for the one-point threshold
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.RadicalBound

variable {V : Type} {h : V → ℝ} {F k m : V → ℕ} {n : ℕ}

/-- Below T^(11/10) a density estimate with a small fixed slack suffices. -/
private theorem lower_box (g : Growth h F n) (hd : Density h F n 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset V,
      (∀ x ∈ S, h x ≤ T ^ (1 + 1 / 10 : ℝ)) → (S.card : ℝ) ≤ C * T ^ (12 / 5 : ℝ) := by
  obtain ⟨C, hc, hd'⟩ := hd (1 / 10) (by norm_num)
  refine ⟨C * exp g.cost, by positivity, ?_⟩
  intro T ht S hs
  have ht' := zero_lt_one.trans_le ht
  have hl := Real.log_nonneg ht
  have he := g.nonneg
  let u := (1 + 1 / 10 : ℝ) * log T
  have hu : 0 ≤ u := by unfold u; positivity
  refine (hd' u (2 * u + g.cost) hu (by positivity) S ?_).trans ?_
  · intro x hx
    have hh := log_le_log (g.height_pos x) (hs x hx)
    rw [Real.log_rpow ht'] at hh
    refine ⟨hh, (g.score_le (j := 2) x).trans ?_⟩
    rw [Nat.cast_ofNat]
    unfold u
    linarith
  · rw [Real.rpow_def_of_pos ht', mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [Real.exp_le_exp]
    unfold u
    linarith

/-- For degree at least six we may use T = X^(1/6) for every genus.
The radical tail makes this bound independent of a height restriction. -/
theorem weak_count (g : Growth h F n) (hd : Density h F n 2) (hp : Pointwise h F n 2)
    (hf : ∀ x, F x = k x * m x ^ 2) (hn : 6 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ S : Finset V,
      (∀ x ∈ S, (k x : ℝ) ≤ X) → (S.card : ℝ) ≤ C * X ^ (2 / 5 : ℝ) := by
  obtain ⟨C, hc, hl⟩ := lower_box g hd
  obtain ⟨κ, D, hκ, hd', hh⟩ :=
    hd.high_tail hp g hf (by decide) (by omega) (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨C + D, by positivity, ?_⟩
  intro X hx S hs
  let T := X ^ (1 / 6 : ℝ)
  have ht : 1 ≤ T := Real.one_le_rpow hx (by norm_num)
  have hx' := zero_le_one.trans hx
  have hsize : X ≤ T ^ (n : ℝ) := by
    unfold T
    rw [← Real.rpow_mul hx']
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have hpw : T ^ (12 / 5 : ℝ) = X ^ (2 / 5 : ℝ) := by
    unfold T
    rw [← Real.rpow_mul hx']
    norm_num
  let small := fun x => h x ≤ T ^ (1 + 1 / 10 : ℝ)
  have hlow := hl T ht (S.filter small) (fun _ hx => (mem_filter.mp hx).2)
  have hhigh := hh T ht (S.filter fun x => ¬ small x) (by
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
    exact ⟨lt_of_not_ge h₂, (hs x h₁).trans hsize⟩)
  have hdT := Real.rpow_le_rpow_of_exponent_le ht
    (show (2 : ℕ) - κ ≤ (12 / 5 : ℝ) by push_cast; linarith)
  rw [← hpw, add_mul]
  refine le_trans ?_ (add_le_add hlow (hhigh.trans (mul_le_mul_of_nonneg_left hdT hd'.le)))
  rw [← Nat.cast_add, card_filter_add_card_filter_not]

end BeyondBox.TwistCrossing
