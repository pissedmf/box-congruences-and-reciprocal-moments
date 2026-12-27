module

public import BeyondBox.SiftTuples.LogModel
public import BeyondBox.SiftTuples.Failure
public import BeyondBox.SiftTuples.Cover

/-!
# Rare single-failure mass at logarithmic accuracy
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {J ρ ι : Type*}

theorem listShare_le_one (K : ℕ) (B : Finset J) :
    listShare K B.card ≤ 1 := by
  have h : (allowed B K).card ≤ B.powerset.card := card_le_card (filter_subset _ _)
  rw [card_powerset] at h
  rw [listShare, ← Nat.cast_sum, ← allowed_card]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity : 0 ≤ (1/2:ℝ)^B.card)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

theorem fairShare_le_one [Fintype ι] [Fintype ρ] (L : ι → ρ → Finset J) (K : ℕ) :
    fairShare L K ≤ 1 := by
  have h (i : ι) (r : ρ) : 0 ≤ listShare K (L i r).card := by unfold listShare; positivity
  exact prod_le_one₀ (fun i _ => prod_nonneg fun r _ => h i r) fun i _ =>
    prod_le_one₀ (fun r _ => h i r) (fun r _ => listShare_le_one K (L i r))

private theorem compress {V P S F E β : ℝ} (hv : 0 ≤ V) (hf : 0 ≤ F) (hf' : F ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (he : |P - S| ≤ E) :
    V * (P * β + |P - S|) * F ≤ V * S * F * β + V * (2 * E) := by
  have h₁ := mul_le_mul_of_nonneg_right ((le_abs_self (P-S)).trans he) hb
  have h₂ := mul_le_mul_of_nonneg_left hb' ((abs_nonneg _).trans he)
  have h₃ : P * β + |P-S| ≤ S * β + 2*E := by linarith
  have h₄ := mul_le_mul_of_nonneg_left hf'
    (mul_nonneg hv (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ((abs_nonneg _).trans he)))
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hv) hf]

namespace ModelData

variable [Fintype ι] [Nonempty ι] [Fintype ρ] {U : Finset ℕ} {P : ι → Finset ℕ}
  {a b : ι → ℕ} {w C q r : ℕ} {s : ℤ} {D : ModelData P U a b w C q r s}
  {H : ι → ℝ} {R A : ℝ}

/-- A relative band error times the actual main term, plus the absolute saving.
No factor depending on the number of observed patterns appears in the latter. -/
theorem Scale.failure (g : D.Scale H R A) (B : ∀ i, J → Finset ↥(P i \ U))
    (L : ι → ρ → Finset J) (K : ℕ) (e : ι → J → ℝ)
    (hb : ∀ i, Pairwise (Disjoint on B i)) (hd : ∀ i, Pairwise (Disjoint on L i))
    (he : ∀ i, ∀ j ∈ univ.biUnion (L i), |2 * bandDensity (B i) j - 1| ≤ e i j)
    (hs : ∑ i, (2 * ∑ j ∈ univ.biUnion (L i), e i j) ≤ 1/2) :
    |(∑ x ∈ box a b with fails D.common C B L K x, modelOnBox q s x) -
      volume a b * singularSeries q s (Fintype.card ι) * fairShare L K| ≤
      volume a b * singularSeries q s (Fintype.card ι) * fairShare L K * bandError L e +
        (12 * (Fintype.card ι:ℝ) + 6) * (∏ i, H i) * R ^ (-A) := by
  have hp := D.common_prime
  have hv := box_weight_error hp D.firstPrimes D.admissible D.common D.hab
    (fun i => (D.localData i).bcap) D.cutoffPos D.shift D.large D.modulus D.productSize D.wtSmall
  have hx := failure_model D.prime D.hab D.cap D.localData D.common (localKinds U q s)
    (cutoff w) (singularSeries q s (Fintype.card ι)) (modelOnBox q s) (mertensProduct_pos w).le
    (partialWeight_bound hp D.firstPrimes _) hv B L K e hb hd he hs
  have hn : 0 ≤ bandError L e := mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => mul_nonneg (by norm_num)
      (sum_nonneg fun j hj => (abs_nonneg _).trans (he i j hj)))
  have hn' : bandError L e ≤ 1 := by unfold bandError; linarith
  have hf : 0 ≤ fairShare L K := prod_nonneg fun _ _ => prod_nonneg fun _ _ => by
    unfold listShare
    positivity
  have h₀ := volume_nonneg D.hab
  have ht := compress h₀ hf (fairShare_le_one L K) hn hn'
    (series_error hp D.firstPrimes D.admissible D.cutoffPos D.shift D.large
      D.modulus D.modulusSize (Fintype.card ι) D.seriesSmall)
  refine (hx.trans (add_le_add le_rfl ht)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right g.volume_le (Real.rpow_nonneg g.positive.le (-A))
  have h₂ := mul_le_mul_of_nonneg_left g.seriesCost h₀
  have h₃ := g.absoluteCost
  unfold absoluteError at h₃
  unfold seriesError at h₂
  linarith

end ModelData

end BeyondBox.SiftTuples

/-!
# Relating the geometric records to divisibility on the integer tuple
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {J ρ ι : Type*} {P : Finset ℕ}

def restrictBands (P : Finset ℕ) (B : J → Finset ℕ) (j : J) : Finset P :=
  univ.filter fun p => p.val ∈ B j

theorem restrictBands_mem {B : J → Finset ℕ} {j : J} {p : P} :
    p ∈ restrictBands P B j ↔ p.val ∈ B j := by simp [restrictBands]

theorem restrictBands_disjoint {B : J → Finset ℕ} (h : Pairwise (Disjoint on B)) :
    Pairwise (Disjoint on restrictBands P B) := by
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp (h hij) (restrictBands_mem.mp hi) (restrictBands_mem.mp hj)

theorem restrictBands_density {B : J → Finset ℕ} {j : J} (h : B j ⊆ P) :
    bandDensity (restrictBands P B) j = density (B j) := by
  unfold bandDensity density
  refine prod_bij (fun p _ => p.val) (fun _ hp => restrictBands_mem.mp hp)
    (fun _ _ _ _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
  exact fun p hp => ⟨⟨p,h hp⟩,restrictBands_mem.mpr hp,rfl⟩

private theorem coord_vacant {Q : ι → Finset ℕ} {U : Finset ℕ} {C : ℕ}
    (h : ∀ i, U ⊆ Q i) (i : ι) (x : ι → ℕ) (hx : 0 < x i) (hc : 0 < C)
    {B : J → Finset ℕ} {j : J} (hs : B j ⊆ Q i \ U)
    (hp : ∀ p ∈ Q i, p.Prime) :
    vacant (restrictBands (Q i \ U) B) j ((separate h C (record Q C x)).2 i) ↔
      emptyBand B j (x i) := by
  have he (p : ↥(Q i \ U)) :
      (separate h C (record Q C x)).2 i p = 0 ↔ ¬p.val ∣ x i := by
    rw [Fin.ext_iff, (hp _ (mem_sdiff.mp p.property).1).dvd_iff_one_le_factorization hx.ne']
    change min ((x i).factorization p.val) C = 0 ↔ ¬1 ≤ (x i).factorization p.val
    omega
  constructor
  · exact fun hv p hb => (he ⟨p,hs hb⟩).mp (hv _ (restrictBands_mem.mpr hb))
  · exact fun hv p hb => (he p).mpr (hv _ (restrictBands_mem.mp hb))

variable [Fintype ρ]

theorem fails_iff {Q : ι → Finset ℕ} {U : Finset ℕ} {C : ℕ}
    (h : ∀ i, U ⊆ Q i) (x : ι → ℕ) (hx : ∀ i, 0 < x i) (hc : 0 < C)
    (B : J → Finset ℕ) (L : ι → ρ → Finset J) (K : ℕ)
    (hs : ∀ i, ∀ j ∈ univ.biUnion (L i), B j ⊆ Q i \ U)
    (hp : ∀ i, ∀ p ∈ Q i, p.Prime) :
    fails h C (fun i => restrictBands (Q i \ U) B) L K x ↔
      ∀ i r, ((L i r).filter fun j => ¬emptyBand B j (x i)).card < K := by
  unfold fails failures
  refine forall_congr' fun i => ?_
  let F := occupied (univ.biUnion (L i)) (vacant (restrictBands (Q i \ U) B))
    ((separate h C (record Q C x)).2 i)
  have he (r : ρ) : F ∩ L i r = (L i r).filter fun j => ¬emptyBand B j (x i) := by
    ext j
    simp only [F, occupied, mem_inter, mem_filter]
    by_cases hj : j ∈ L i r
    · have ht : j ∈ univ.biUnion (L i) := mem_biUnion.mpr ⟨r,mem_univ _,hj⟩
      simp only [coord_vacant h i x (hx i) hc (hs i j ht) (hp i), ht, hj, true_and, and_true]
    · simp [hj]
  rw [patterns_mem, and_iff_right (show F ⊆ univ.biUnion (L i) from filter_subset _ _)]
  exact forall_congr' fun r => by rw [he]

end BeyondBox.SiftTuples
