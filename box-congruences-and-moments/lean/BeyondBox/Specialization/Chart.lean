module

public import BeyondBox.Specialization.Tests

/-!
# Measured points over a localized order

The equations are imposed only on counted sites. The separation
conditions are imposed on *every* input in each entire block. They
are retained under every map to a nontrivial ring.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.Specialization.Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

variable {A : Type*} [CommRing A] (G : Chart K)

abbrev Matrices (D K : ι → Type*) (A : Type*) [CommRing A] :=
  ∀ i, (D i → ℤ) →+ (K i → A)

def value (a : Matrices D K A) (b : Out K A) (x : Digits D) : Out K A :=
  fun i => a i (x i) + b i

def push {B : Type*} [CommRing B] (h : A →+* B) (a : Matrices D K A) : Matrices D K B :=
  fun i => {
    toFun := fun x j => h (a i x j)
    map_zero' := by funext; simp
    map_add' := by intros; funext; simp
  }

def Separating (s : ∀ i, Widths (D i)) (a : Maps D K p) (u : Matrices D K A) : Prop :=
  ∀ i, ∀ x ∈ (s i).grid, ∀ y ∈ (s i).grid, a i x ≠ a i y →
    ∃ j, IsUnit (u i x j - u i y j)

def Realizes (A : Type*) [CommRing A] (s : ∀ i, Widths (D i)) (a : Maps D K p)
    (E : Finset (Digits D)) (k : ℕ) : Prop :=
  ∃ (u : Matrices D K A) (b : Out K A) (c : G.Param → A),
    Separating s a u ∧ ∀ x ∈ E, G.Pass c k (value u b x)

variable {G} {s : ∀ i, Widths (D i)} {a : Maps D K p} {E : Finset (Digits D)}
  {k : ℕ}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (K i)] in
theorem original {c : G.Param → ZMod p} {b : Values K p}
    (hr : ∀ x ∈ E, G.Pass c k (observe a b x)) :
    G.Realizes (ZMod p) s a E k := by
  refine ⟨a,b,c,?_,hr⟩
  intro i x _ y _ hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact ⟨j,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hj)⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (K i)] [Fact p.Prime] in
theorem reduce {q : ℕ} [Fact q.Prime] (h : A →+* ZMod q)
    (hr : G.Realizes A s a E k) :
    ∃ (a' : Maps D K q) (b' : Values K q) (R' : ℕ → Values K q → Prop), G.family q R' ∧
      Reflects s a a' ∧ ∀ x ∈ E, R' k (observe a' b' x) := by
  obtain ⟨u,b,c,hs,hp⟩ := hr
  refine ⟨push h u,post h b,G.Pass (h ∘ c),⟨_,rfl⟩,?_,?_⟩
  · intro i x hx y hy he
    by_contra hne
    obtain ⟨j,hj⟩ := hs i x hx y hy hne
    have hh := (hj.map h).ne_zero
    rw [map_sub] at hh
    exact hh (sub_eq_zero.mpr (congrFun he j))
  · intro x hx
    have he : observe (push h u) (post h b) x = post h (value u b x) := by
      funext i j
      simp [observe,push,post,value]
    rw [he]
    exact G.pass_map h (hp x hx)

/-- Two independent bounds. The primitive-element polynomial is small
uniformly in k. The permitted denominator can absorb all the tests. -/
def Small (G : Chart K) (s : ∀ i, Widths (D i)) (a : Maps D K p)
    (E : Finset (Digits D)) (k n e : ℕ) : Prop :=
  let M := (productGrid s).card
  ∃ (f : ℤ[X]) (N : ℕ), 0 < N ∧ N ≤ M^(M^3) ∧ f.Monic ∧ 0 < f.natDegree ∧
    f.natDegree ≤ n ∧ (∀ j < f.natDegree, (f.coeff j).natAbs ≤ M^e) ∧
      G.Realizes (Model f N) s a E k

end BeyondBox.Specialization.Chart
