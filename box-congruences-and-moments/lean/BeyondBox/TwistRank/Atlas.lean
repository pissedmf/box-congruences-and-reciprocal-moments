module

public import BeyondBox.TwistRank.Quotient
public import BeyondBox.TwistRank.Spectrum

/-!
# Grouping admissible tuples by cover and exponent
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- The index type T ranges over the admissible tuples for a fixed curve,
cutoff and sign convention. K indexes equivalence classes of covers.
The tests are already transported to the representative and saturated
by the stabilizer, including the simultaneous choice of sign. -/
structure Atlas (T K A D : Type*) (r : ℕ) where
  shape : T → Shape r
  key : T → K
  chart : K → Chart A D
  test : T → ℝ → Finset A
  stable : ∀ t X, ∀ x ∈ test t X, (chart (key t)).orbit x ⊆ test t X
  same_genus : ∀ t u, key t = key u → (shape t).genus = (shape u).genus

namespace Atlas

variable {T K A D : Type*} {r : ℕ} (L : Atlas T K A D r) {c b : ℝ}

def images (t : T) (X : ℝ) : Finset D := (L.chart (L.key t)).labels (L.test t X)

def tag (c : ℝ) (t : T) : K × ℝ := (L.key t, (L.shape t).rate c)

def block (c : ℝ) (s : Finset T) (j : K × ℝ) := s.filter fun t => L.tag c t = j

def vectors (c : ℝ) (s : Finset T) (j : K × ℝ) := joined (L.block c s j) L.test

def twists (c : ℝ) (s : Finset T) (j : K × ℝ) (X : ℝ) : Finset D :=
  (L.chart j.1).labels (L.vectors c s j X)

theorem regroup (c : ℝ) (s : Finset T) :
    joined (s.image (L.tag c)) (L.twists c s) = joined s L.images := by
  funext X
  ext d
  simp only [joined, mem_biUnion, twists, Chart.labels, mem_image, vectors, block,
    mem_filter, images]
  constructor
  · rintro ⟨j, -, x, ⟨t, ⟨ht, rfl⟩, hx⟩, he⟩
    exact ⟨t, ht, x, hx, he⟩
  · rintro ⟨t, ht, x, hx, he⟩
    exact ⟨L.tag c t, ⟨t, ht, rfl⟩, x, ⟨t, ⟨ht, rfl⟩, hx⟩, he⟩

theorem vectors_stable (c : ℝ) (s : Finset T) (j : K × ℝ) (X : ℝ)
    (x : A) (hx : x ∈ L.vectors c s j X) :
    (L.chart j.1).orbit x ⊆ L.vectors c s j X := by
  obtain ⟨t, ht, h⟩ := mem_biUnion.mp hx
  have hj : L.tag c t = j := (mem_filter.mp ht).2
  subst j
  exact fun y hy => mem_biUnion.mpr ⟨t, ht, L.stable t X x h hy⟩

/-- Equal-rate tuples on the same cover are either in the slack regime
for at least one test or have identical maximal degrees. -/
theorem slack_or_equal (hc : 0 < c) (s : Finset T) (j : K × ℝ) :
    (∃ t ∈ L.block c s j, 1 / ((L.shape t).genus + 1 : ℝ) < 4*c / (L.shape t).degree) ∨
    ∀ t ∈ L.block c s j, ∀ u ∈ L.block c s j, (L.shape t).degree = (L.shape u).degree := by
  by_cases h : ∃ t ∈ L.block c s j,
      1 / ((L.shape t).genus + 1 : ℝ) < 4*c / (L.shape t).degree
  · exact Or.inl h
  right
  push Not at h
  have aux (t : T) (ht : t ∈ L.block c s j) : 4 * c / (L.shape t).degree = j.2 := by
    have he : L.tag c t = j := (mem_filter.mp ht).2
    exact (min_eq_right (h t ht)).symm.trans (congrArg Prod.snd he)
  intro t ht u hu
  have he := (aux t ht).trans (aux u hu).symm
  rw [div_eq_div_iff (L.shape t).degree_pos.ne' (L.shape u).degree_pos.ne'] at he
  exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (by positivity : 4*c ≠ 0) he.symm)

/-- The local hypotheses used by the finite-collection argument. -/
def Estimates (c : ℝ) : Prop :=
  ∀ s : Finset T, ∀ j ∈ s.image (L.tag c),
    Law j.2 (count (L.vectors c s j)) ∧
    Saved j.2 ((L.chart j.1).tail (L.vectors c s j) j.2)

def Collisions : Prop :=
  (∀ k, Sparse (L.chart k).Includes) ∧
    ∀ k l, k ≠ l → Sparse ((L.chart k).IncludesCross (L.chart l))

theorem finite_law (hc : 0 < c) (hP : L.Estimates c) (hC : L.Collisions)
    (s : Finset T) (he : ∀ t ∈ s, (L.shape t).rate c ≤ b)
    (hm : ∃ t ∈ s, (L.shape t).rate c = b) :
    Law b (count (joined s L.images)) := by
  obtain ⟨t, ht, htb⟩ := hm
  have hb : 0 < b := htb ▸ (L.shape t).rate_pos hc
  rw [← L.regroup c s]
  refine law_union _ _ Prod.snd ?_ ⟨_, mem_image_of_mem _ ht, htb⟩ ?_ ?_
  · intro j hj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
    exact he u hu
  · intro j hj
    obtain ⟨⟨a, ha, h⟩, high⟩ := hP s j hj
    have hpos : 0 < j.2 := by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hj
      exact (L.shape u).rate_pos hc
    have := (L.chart j.1).pos
    exact ⟨_, div_pos ha (by positivity), (L.chart j.1).leading hpos _
      (L.vectors_stable c s j) (hC.1 _) high h⟩
  · intro i hi hib j hj hjb hij
    have hne : i.1 ≠ j.1 := fun h => hij (Prod.ext h (hib.trans hjb.symm))
    have h₁ := (hP s i hi).2
    have h₂ := (hP s j hj).2
    rw [hib] at h₁
    rw [hjb] at h₂
    exact Chart.overlap _ _ hb _ _ (hC.2 _ _ hne) h₁ h₂

end Atlas
end BeyondBox.TwistRank
