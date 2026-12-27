module

public import BeyondBox.SiftTuples.Relative
public import BeyondBox.SiftTuples.Geometric
public import BeyondBox.SiftTuples.Tensor
public import BeyondBox.SiftTuples.Model

/-!
# Empty-band probabilities from geometric variables
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {P : Finset ℕ} {C : ℕ} {J ρ : Type*}

def vacant (B : J → Finset P) (j : J) (x : Exps P C) : Prop :=
  ∀ p ∈ B j, x p = 0

def bandDensity (B : J → Finset P) (j : J) : ℝ :=
  ∏ p ∈ B j, (1 - 1 / (p.val : ℝ))

theorem empty_primes (S : Finset P) (hc : 0 < C) :
    event (geoLaw P C) (fun x => ∀ p ∈ S, x p = 0) =
      ∏ p ∈ S, (1 - 1 / (p.val : ℝ)) := by
  let r (p : P) := 1 / (p.val : ℝ)
  let g (p : P) (e : Fin (C+1)) := if p ∈ S then
    (if e = 0 then geo (r p) C e else 0) else geo (r p) C e
  have h (x : Exps P C) : (if ∀ p ∈ S, x p = 0 then geoLaw P C x else 0) =
      ∏ p : P, g p (x p) := by
    split
    · rename_i hx
      refine prod_congr rfl fun p _ => ?_
      by_cases hp : p ∈ S
      · simp [g, hx p hp, hp, r]
      · simp [g, hp, r]
    · rename_i hx
      obtain ⟨p, hp⟩ := not_forall.mp hx
      obtain ⟨hs, he⟩ := not_imp.mp hp
      exact (prod_eq_zero (mem_univ p) (by simp [g, hs, he])).symm
  trans ∑ x : Exps P C, ∏ p : P, g p (x p)
  · unfold event
    refine sum_congr rfl fun x _ => Eq.trans ?_ (h x)
    simp
  rw [← Fintype.prod_sum, ← prod_subset (subset_univ S) (f := fun p => ∑ y, g p y)]
  · refine prod_congr rfl fun p hp => ?_
    simp [g, hp, geo_zero _ hc, r]
  · exact fun p _ hp => by simp [g, hp, geo_sum]

theorem band_moments (B : J → Finset P) (hb : Pairwise (Disjoint on B))
    (hc : 0 < C) : emptyMoments (geoLaw P C) (vacant B) (bandDensity B) := by
  intro F
  have he (x : Exps P C) : (∀ j ∈ F, vacant B j x) ↔
      ∀ p ∈ F.biUnion B, x p = 0 := by
    constructor
    · intro h p hp
      obtain ⟨j, hj, hP⟩ := mem_biUnion.mp hp
      exact h j hj p hP
    · exact fun h j hj p hp => h p (mem_biUnion.mpr ⟨j, hj, hp⟩)
  rw [event_congr _ he, empty_primes _ hc, prod_biUnion (fun _ _ _ _ h => hb h)]
  rfl

/-- The event that all available lists have fewer than K occupied bands. -/
def failures [Fintype ρ] (B : J → Finset P) (L : ρ → Finset J)
    (K : ℕ) (x : Exps P C) : Prop :=
  occupied (univ.biUnion L) (vacant B) x ∈ patterns L K

theorem independent_events {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (A : ∀ i, X i → Prop) :
    event (independent w) (fun x => ∀ i, A i (x i)) = ∏ i, event (w i) (A i) := by
  unfold event independent
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    exact prod_congr rfl fun i _ => by rw [ite_eq_left (h i)]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem all_failures {ι : Type*} [Fintype ι] [Fintype ρ]
    (P : ι → Finset ℕ) (B : ∀ i, J → Finset (P i)) (L : ι → ρ → Finset J)
    (K : ℕ) (e : ι → J → ℝ) (hc : 0 < C)
    (hb : ∀ i, Pairwise (Disjoint on B i)) (hd : ∀ i, Pairwise (Disjoint on L i))
    (he : ∀ i, ∀ j ∈ univ.biUnion (L i), |2 * bandDensity (B i) j - 1| ≤ e i j)
    (hs : ∑ i, (2 * ∑ j ∈ univ.biUnion (L i), e i j) ≤ 1/2) :
    |event (independent (fun i => geoLaw (P i) C))
        (fun x => ∀ i, failures (B i) (L i) K (x i)) -
      ∏ i, ∏ r, listShare K (L i r).card| ≤
      (2 * ∑ i, (2 * ∑ j ∈ univ.biUnion (L i), e i j)) *
        ∏ i, ∏ r, listShare K (L i r).card := by
  have hn (i : ι) : 0 ≤ 2 * ∑ j ∈ univ.biUnion (L i), e i j :=
    mul_nonneg (by norm_num) (sum_nonneg fun j hj => (abs_nonneg _).trans (he i j hj))
  rw [independent_events]
  refine relative_product _ _ _ _ ?_ (fun i _ => hn i) ?_ hs
  · exact fun _ _ => prod_nonneg fun _ _ => by unfold listShare; positivity
  intro i _
  have hh := single_le_sum (s := univ) (fun i _ => hn i) (mem_univ i)
  have hs₁ : (∑ j ∈ univ.biUnion (L i), e i j) ≤ 1/2 := by linarith [hh.trans hs]
  exact failing_lists (band_moments (B i) (hb i) hc) (L i) K (hd i) (e i) (he i) hs₁

end BeyondBox.SiftTuples

/-!
# Relative model mass of the primary failures
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {ι ρ J : Type*} [Fintype ι] [Nonempty ι] [Fintype ρ]
  {U : Finset ℕ} {C : ℕ} {P : ι → Finset ℕ}

def fairShare (L : ι → ρ → Finset J) (K : ℕ) :=
  ∏ i, ∏ r, listShare K (L i r).card

def bandError (L : ι → ρ → Finset J) (e : ι → J → ℝ) :=
  2 * ∑ i, (2 * ∑ j ∈ univ.biUnion (L i), e i j)

def fails (h : ∀ i, U ⊆ P i) (C : ℕ) (B : ∀ i, J → Finset ↥(P i \ U))
    (L : ι → ρ → Finset J) (K : ℕ) (x : ι → ℕ) : Prop :=
  ∀ i, failures (B i) (L i) K ((separate h C (record P C x)).2 i)

/-- Rare failure patterns can be summed with a relative band approximation error.
The separate absolute term pays for the geometric comparison and the truncation. -/
theorem failure_model {a b : ι → ℕ}
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p) (hab : ∀ i, a i ≤ b i) (hc : 0 < C)
    (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    (h : ∀ i, U ⊆ P i) (k : U → Kind) (keep : U → Prop) (S : ℝ)
    (v : (ι → ℕ) → ℝ)
    {M E : ℝ} (hM : 0 ≤ M) (hw : ∀ z : Evidence ι U C, |partialWeight k keep z| ≤ M)
    (hv : ∑ x ∈ box a b, |v x - modelWeight h k keep (record P C x)| ≤ E)
    (B : ∀ i, J → Finset ↥(P i \ U)) (L : ι → ρ → Finset J) (K : ℕ) (e : ι → J → ℝ)
    (hb : ∀ i, Pairwise (Disjoint on B i)) (hd : ∀ i, Pairwise (Disjoint on L i))
    (he : ∀ i, ∀ j ∈ univ.biUnion (L i), |2 * bandDensity (B i) j - 1| ≤ e i j)
    (hs : ∑ i, (2 * ∑ j ∈ univ.biUnion (L i), e i j) ≤ 1/2) :
    |(∑ x ∈ box a b with fails h C B L K x, v x) - volume a b * S * fairShare L K| ≤
      E + M * boxError a b (fun i => (d i).error) +
      volume a b * (partialSeries k keep (Fintype.card ι) * bandError L e +
        |partialSeries k keep (Fintype.card ι) - S|) * fairShare L K := by
  let i := Classical.arbitrary ι
  have hU : ∀ p ∈ U, Nat.Prime p := fun p hp' => hp i p (h i hp')
  let G (z : Residual P U C) := ∀ i, failures (B i) (L i) K (z i)
  let f (z : Evidence ι U C × Residual P U C) := @decide (G z.2) (Classical.propDecidable _)
  have hx := weighted_box hp hab d h k keep {true} f v hM hw hv
  have hspl : push univ f (splitLaw P k keep) true = event (residualLaw P U C) G :=
    split_event hU hc P k keep G
  rw [sum_singleton, hspl] at hx
  let F := fairShare L K
  let W := partialSeries k keep (Fintype.card ι)
  let V := volume a b
  let m := event (residualLaw P U C) G
  have herr : |m - F| ≤ bandError L e * F :=
    all_failures (fun i => P i \ U) B L K e hc hb hd he hs
  have hV := volume_nonneg hab
  have hW := (partialSeries_pos hU k keep (Fintype.card ι)).le
  have hF : 0 ≤ F := prod_nonneg fun _ _ =>
    prod_nonneg fun _ _ => by unfold listShare; positivity
  have hleft : push (box a b) ((f ∘ separate h C) ∘ record P C) v true =
      ∑ x ∈ box a b with fails h C B L K x, v x := by
    rw [push, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases ht : fails h C B L K x
    · rw [ite_eq_left ht, ite_eq_left]
      exact @decide_eq_true _ (Classical.propDecidable _) ht
    · rw [ite_eq_right ht, ite_eq_right]
      exact fun hf => ht (@of_decide_eq_true _ (Classical.propDecidable _) hf)
  rw [hleft] at hx
  refine (abs_sub_le _ (V * W * m) _).trans (add_le_add hx ?_)
  refine (abs_sub_le _ (V * W * F) _).trans ?_
  rw [← mul_sub, ← sub_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ V * W from mul_nonneg hV hW), abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ V from hV), abs_of_nonneg hF]
  exact (add_le_add (mul_le_mul_of_nonneg_left herr (mul_nonneg hV hW)) le_rfl).trans_eq (by
    unfold V W F
    ring)

end BeyondBox.SiftTuples
