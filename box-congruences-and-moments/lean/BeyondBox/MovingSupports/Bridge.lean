module

public import BeyondBox.MovingSupports.Polynomial
public import BeyondBox.MovingSupports.GeometricRows

/-!
# Geometric transfer for actual total-degree tests
-/

@[expose] public section

noncomputable section

open Finset Filter MvPolynomial
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P Y : Type} {N n : ℕ} {S : SupportSystem P Y}
    {y : ℕ → Y} {X : ℕ → ℝ} {a b : ℝ} {A : ℕ → Finset P}
    {coords : P → Fin N → ℚ}
    {transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop}

theorem rectangular_degree (coords : P → Fin N → ℚ) (j k : Fin N)
    (c : Index n → ℚ) :
    Degree coords (3*n) (fun x ↦ ∑ i, c i * mon (coords x j) (coords x k) i) := by
  let q (i : Index n) : MvPolynomial (Fin N) ℚ :=
    C (c i) * (MvPolynomial.X j ^ xDeg i * MvPolynomial.X k ^ yDeg i)
  refine ⟨∑ i, q i, totalDegree_finsetSum_le ?_,?_⟩
  · intro i _
    unfold q
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow,totalDegree_X_pow]
    exact (Nat.le_add_left _ _).trans_eq (total_degree i)
  intro x
  simp [q,mon]

namespace MovingChart

variable (G : MovingChart X a b A (S.points ∘ y) (Degree coords) transverse)

/-- Data obtained from two independent coordinates on a geometric
support by applying bounded-degree decomposition to the polynomial cut.
No nonvanishing on the rational points is part of this condition. -/
def AlgebraicPairs (S : SupportSystem P Y) (y : ℕ → Y)
    (G : MovingChart X a b A (S.points ∘ y) (Degree coords) transverse) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ K, ∀ᶠ i in atTop,
    ∃ (B : Chart (G.red i) (A i) (window (X i) a b) (X i) G.C)
      (j k : Fin N), B.coord = coords ∧ ∀ c : Index n → ℚ, c ≠ 0 →
      S.Cover (y i) K {x | ∑ t, c t * mon (coords x j) (coords x k) t = 0}

theorem pairs (h : AlgebraicPairs S y G) : PairCuts S y G := by
  intro n hn
  obtain ⟨K,hK⟩ := h n hn
  refine ⟨3*n,K,?_⟩
  filter_upwards [hK] with i hi
  obtain ⟨B,j,k,he,hcut⟩ := hi
  refine ⟨B,j,k,fun c hc ↦ ?_⟩
  rw [he]
  exact ⟨rectangular_degree coords j k c,hcut c hc⟩

theorem restrictions (G : MovingChart X a b A (S.points ∘ y) (Degree coords) transverse)
    (he : S.GeometricEscape A y) (D : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ᶠ i in atTop,
      Nonempty (Restrictions (S.points (y i)) (Degree coords D) H) := by
  have hf : ∀ᶠ i in atTop, (S.points (y i)).Nonempty := by
    filter_upwards [G.sites,he.avoid 0] with i hi hi'
    have h : S.Cover (y i) 0 ∅ := ⟨∅,by simp⟩
    obtain ⟨x,hx,_⟩ := hi' _ h
    exact ⟨x,hi x hx⟩
  obtain ⟨H,u,hu⟩ := degree_coordinates coords D
  obtain ⟨i,hi⟩ := hf.exists
  obtain ⟨B⟩ := hu.restrict hi
  exact ⟨_,B.pos.trans_le B.le,hf.mono fun _ h ↦ hu.restrict h⟩

theorem polynomial_select (g : Growth X a b A) (hb : Barthe)
    (he : S.GeometricEscape A y) (hd : S.Decomposition)
    {B : ℕ} (hy : ∀ i, S.degree (y i) ≤ B)
    (hcut : ∀ D, ∃ K, ∀ f, Degree coords D f → S.cut K {x | f x = 0})
    (h : G.Curve ∨ AlgebraicPairs S y G) :
    TransverseSelection N X a b A (S.points ∘ y) (Degree coords) transverse := by
  exact G.select_of_support g hb he hd hy hcut
    (h.imp_right fun hs ↦ ⟨G.restrictions he,G.pairs hs⟩)

end MovingChart
end BeyondBox.MovingSupports
