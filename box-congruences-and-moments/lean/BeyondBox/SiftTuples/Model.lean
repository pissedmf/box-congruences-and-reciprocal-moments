module

public import BeyondBox.SiftTuples.Joint
public import BeyondBox.SiftTuples.Box
public import BeyondBox.SiftTuples.Patterns

/-!
# Weighted projection for arbitrary observations and failure flags
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι γ : Type*} [Fintype ι] [Nonempty ι]
  {U : Finset ℕ} {C : ℕ} {P : ι → Finset ℕ}

abbrev Residual (P : ι → Finset ℕ) (U : Finset ℕ) (C : ℕ) := ∀ i, Exps (P i \ U) C

def modelWeight (h : ∀ i, U ⊆ P i) (k : U → Kind) (keep : U → Prop)
    (x : ∀ i, Single (P i) C) := partialWeight k keep (separate h C x).1

def splitLaw (P : ι → Finset ℕ) (k : U → Kind) (keep : U → Prop)
    (x : Evidence ι U C × Residual P U C) : ℝ :=
  jointLaw k keep x.1 * residualLaw P U C x.2

omit [Nonempty ι] in
theorem model_identity (hp : ∀ p ∈ U, Nat.Prime p) (h : ∀ i, U ⊆ P i)
    (k : U → Kind) (keep : U → Prop) (V : ℝ)
    (f : Evidence ι U C × Residual P U C → γ) (y : γ) :
    push univ (f ∘ separate h C) (fun x => modelWeight h k keep x * (V * baseLaw P C x)) y =
    V * partialSeries k keep (Fintype.card ι) * push univ f (splitLaw P k keep) y := by
  unfold push
  rw [mul_sum]
  refine Fintype.sum_equiv (separate h C) _ _ fun x => ?_
  dsimp only [Function.comp_apply]
  by_cases hx : f (separate h C x) = y
  · rw [ite_eq_left hx, ite_eq_left hx, baseLaw, separate_law h x, modelWeight, splitLaw]
    have hw := weight_identity hp k keep (separate h C x).1
    calc
      _ = V * (partialWeight k keep (separate h C x).1 * evidenceLaw U C (separate h C x).1)
        * residualLaw P U C (separate h C x).2 := by ring
      _ = _ := by rw [hw]; ring
  · simp [hx]

omit [Nonempty ι] in
theorem split_marginal (P : ι → Finset ℕ) (k : U → Kind) (keep : U → Prop)
    (f : Evidence ι U C → γ) (y : γ) :
    push univ (fun z : Evidence ι U C × Residual P U C => f z.1) (splitLaw P k keep) y =
      push univ f (jointLaw k keep) y := by
  unfold splitLaw
  rw [push_product, residualLaw_sum, mul_one]

theorem split_event (hp : ∀ p ∈ U, Nat.Prime p) (hc : 0 < C)
    (P : ι → Finset ℕ) (k : U → Kind) (keep : U → Prop)
    (G : Residual P U C → Prop) :
    push univ (fun z : Evidence ι U C × Residual P U C => decide (G z.2))
      (splitLaw P k keep) true = event (residualLaw P U C) G := by
  unfold push splitLaw event
  rw [Fintype.sum_prod_type]
  simp only [decide_eq_true_eq, ← mul_ite_zero, ← mul_sum, ← sum_mul, jointLaw_sum hp hc, one_mul]

/-- The error before replacing the truncated factors by the full series. -/
theorem weighted_box {a b : ι → ℕ}
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p) (hab : ∀ i, a i ≤ b i)
    (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    (h : ∀ i, U ⊆ P i) (k : U → Kind) (keep : U → Prop)
    (A : Finset γ) (f : Evidence ι U C × Residual P U C → γ) (v : (ι → ℕ) → ℝ)
    {M E : ℝ} (hM : 0 ≤ M) (hw : ∀ z : Evidence ι U C, |partialWeight k keep z| ≤ M)
    (hv : ∑ x ∈ box a b, |v x - modelWeight h k keep (record P C x)| ≤ E) :
    (∑ y ∈ A, |push (box a b) ((f ∘ separate h C) ∘ record P C) v y -
      volume a b * partialSeries k keep (Fintype.card ι) *
      push univ f (splitLaw P k keep) y|) ≤
      E + M * boxError a b (fun i => (d i).error) := by
  let i := Classical.arbitrary ι
  have hU : ∀ p ∈ U, Nat.Prime p := fun p hp' => hp i p (h i hp')
  have H := box_projection hp hab d A (f ∘ separate h C) v (modelWeight h k keep) hM
    (fun x => hw (separate h C x).1) hv
  simp_rw [model_identity hU h k keep] at H
  exact H

end BeyondBox.SiftTuples

/-!
# Finite estimates for the plain and small-prime model on every subbox
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι γ : Type*} [Fintype ι] [Nonempty ι]
  {U : Finset ℕ} {C : ℕ} {P : ι → Finset ℕ}

theorem push_scale {α : Type*} (A : Finset α) (f : α → γ) (v : α → ℝ) (t : ℝ) (y : γ) :
    push A f (fun x => t * v x) y = t * push A f v y := by
  simp [push, mul_sum, mul_ite]

omit [Nonempty ι] in
theorem volume_nonneg {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i) : 0 ≤ volume a b :=
  prod_nonneg fun i _ => sub_nonneg.mpr (by exact_mod_cast hab i)

theorem marginal_change (hp : ∀ p ∈ U, Nat.Prime p) (hc : 0 < C)
    (k : U → Kind) (keep : U → Prop) (hs : ∀ p, k p = .shift → keep p)
    (A : Finset γ) (f : Evidence ι U C → γ) {V S : ℝ} (hV : 0 ≤ V) :
    (∑ y ∈ A, |V * partialSeries k keep (Fintype.card ι) * push univ f (jointLaw k keep) y -
        V * S * push univ f (jointLaw k (fun _ => True)) y|) ≤
      V * (partialSeries k keep (Fintype.card ι) * tiltCost keep (Fintype.card ι) +
        |partialSeries k keep (Fintype.card ι) - S|) := by
  have h₀ := partialSeries_pos hp k keep (Fintype.card ι)
  have hh := normalized_error (V := V*S) (jointLaw_nonneg (ι := ι) hp k (fun _ => True))
    (jointLaw_sum hp hc k (fun _ => True))
    (mul_nonneg hV h₀.le) (jointLaw_change hp hc k keep hs)
  have h := push_contraction univ A f
    (fun y => V * partialSeries k keep (Fintype.card ι) * jointLaw k keep y)
    (fun y => V * S * jointLaw k (fun _ => True) y)
  simp_rw [push_scale] at h
  refine h.trans (hh.trans_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg hV, mul_add, mul_assoc]

theorem small_model {a b : ι → ℕ}
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p) (hab : ∀ i, a i ≤ b i) (hc : 0 < C)
    (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    (h : ∀ i, U ⊆ P i) (k : U → Kind) (keep : U → Prop)
    (hs : ∀ p, k p = .shift → keep p) (S : ℝ)
    (A : Finset γ) (f : Evidence ι U C → γ) (v : (ι → ℕ) → ℝ)
    {M E : ℝ} (hM : 0 ≤ M) (hw : ∀ z : Evidence ι U C, |partialWeight k keep z| ≤ M)
    (hv : ∑ x ∈ box a b, |v x - modelWeight h k keep (record P C x)| ≤ E) :
    (∑ y ∈ A, |push (box a b) (fun x => f (separate h C (record P C x)).1) v y -
      volume a b * S * push univ f (jointLaw k (fun _ => True)) y|) ≤
      E + M * boxError a b (fun i => (d i).error) +
      volume a b * (partialSeries k keep (Fintype.card ι) * tiltCost keep (Fintype.card ι) +
        |partialSeries k keep (Fintype.card ι) - S|) := by
  let i := Classical.arbitrary ι
  have hU : ∀ p ∈ U, Nat.Prime p := fun p hp' => hp i p (h i hp')
  have hx := weighted_box hp hab d h k keep A (fun z => f z.1) v hM hw hv
  simp_rw [split_marginal] at hx
  refine le_trans ?_ (add_le_add hx (marginal_change hU hc k keep hs A f (volume_nonneg hab)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => abs_sub_le _ _ _

theorem plain_model {a b : ι → ℕ}
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p) (hab : ∀ i, a i ≤ b i) (hc : 0 < C)
    (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    (h : ∀ i, U ⊆ P i) (k : U → Kind) (keep : U → Prop) (S : ℝ)
    (v : (ι → ℕ) → ℝ)
    {M E : ℝ} (hM : 0 ≤ M) (hw : ∀ z : Evidence ι U C, |partialWeight k keep z| ≤ M)
    (hv : ∑ x ∈ box a b, |v x - modelWeight h k keep (record P C x)| ≤ E) :
    |(∑ x ∈ box a b, v x) - volume a b * S| ≤
      E + M * boxError a b (fun i => (d i).error) +
      volume a b * |partialSeries k keep (Fintype.card ι) - S| := by
  let i := Classical.arbitrary ι
  have hU : ∀ p ∈ U, Nat.Prime p := fun p hp' => hp i p (h i hp')
  have hx := weighted_box hp hab d h k keep {()} (fun z => (fun _ => ()) z.1) v hM hw hv
  have he : push univ (fun z : Evidence ι U C × Residual P U C => ())
      (splitLaw P k keep) () = 1 := by
    rw [split_marginal P k keep (fun _ => ())]
    simp [push, jointLaw_sum hU hc]
  rw [sum_singleton, he, mul_one] at hx
  simp only [push, Function.comp_apply, ite_true] at hx
  refine (abs_sub_le _ (volume a b * partialSeries k keep (Fintype.card ι)) _).trans
    (add_le_add hx ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (volume_nonneg hab)]

end BeyondBox.SiftTuples
