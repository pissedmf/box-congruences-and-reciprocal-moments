module

public import BeyondBox.MovingSupports.Selection
public import BeyondBox.MovingSupports.Geometric

/-!
# One parameter family, fixed-degree interpolation and shrinking
-/

@[expose] public section


noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.MovingSupports

namespace SupportSystem

variable {P Y : Type} {S : SupportSystem P Y}

variable {A : ℕ → Finset P} {y : ℕ → Y}

theorem Escapes.subsequence (he : S.Escapes A y) {u : ℕ → ℕ} (hu : StrictMono u) :
    S.Escapes (A ∘ u) (y ∘ u) :=
  fun D ε hε ↦ hu.tendsto_atTop.eventually (he D ε hε)

/-- Complements of fibrewise principal opens cost at most half of each
sample, after discarding finitely many terms. -/
theorem Escapes.shrink (he : S.Escapes A y) (V : ℕ → Set P) {D : ℕ}
    (hv : ∀ᶠ i in atTop, S.cut D (V i) ∧ ¬ S.points (y i) ⊆ V i) :
    let T := fun i ↦ (A i).filter (· ∉ V i)
    (∀ᶠ i in atTop, (A i).card ≤ 2 * (T i).card) ∧ S.Escapes T y := by
  intro T
  have hhalf : ∀ᶠ i in atTop, (A i).card ≤ 2 * (T i).card := by
    filter_upwards [he D (1/2) (by norm_num), hv] with i hi hi'
    have h1 := hi _ hi'.1 hi'.2
    have h2 : (((A i).filter (· ∈ V i)).card : ℝ) + (T i).card = (A i).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := A i) (· ∈ V i)
    have : ((A i).card : ℝ) ≤ 2 * (T i).card := by linarith
    exact_mod_cast this
  refine ⟨hhalf,?_⟩
  intro B ε hε
  filter_upwards [hhalf, he B (ε / 2) (by positivity)] with i hi hi' W hw hw'
  have hs : T i ⊆ A i := filter_subset _ _
  calc
    _ ≤ (((A i).filter (· ∈ W)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))
    _ < ε / 2 * (A i).card := hi' W hw hw'
    _ ≤ _ := by
      have h : ((A i).card : ℝ) ≤ 2 * (T i).card := by exact_mod_cast hi
      nlinarith

/-- Uniform escape forces every fixed-degree equation vanishing on the
retained set to vanish on the entire support. -/
theorem Escapes.vanish (he : S.Escapes A y) (D : ℕ) :
    ∀ᶠ i in atTop, ∀ V, S.cut D V → (∀ x ∈ A i, x ∈ V) → S.points (y i) ⊆ V := by
  filter_upwards [he D 1 one_pos] with i hi V hv ha
  by_contra hh
  have h := hi _ hv hh
  rw [filter_true_of_mem ha, one_mul] at h
  exact h.false

end SupportSystem
end BeyondBox.MovingSupports

end

/-!
## Bounded decomposition of rational traces by Galois descent
-/


noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P Y Z : Type} {S : SupportSystem P Y}

/-- Geometric components before descent. Points record only the rational
trace, so properness must be tested geometrically. -/
structure Pieces (S : SupportSystem P Y) (Z : Type) where
  dim : Z → ℕ
  degree : Z → ℕ
  points : Z → Set P
  proper : Z → Z → Prop
  conjugate : ∀ z, (∃ y, S.dim y = dim z ∧ S.degree y = degree z ∧ S.points y = points z) ∨
    ∃ z', proper z z' ∧ degree z' = degree z ∧ points z ⊆ points z'
  bezout : ∀ B, ∃ K : ℕ, ∀ z z', proper z z' → degree z ≤ B → degree z' ≤ B →
    ∃ s : Finset Z, s.card ≤ K ∧ (∀ t ∈ s, dim t < dim z ∧ degree t ≤ K) ∧
      ∀ x ∈ points z, x ∈ points z' → ∃ t ∈ s, x ∈ points t
  cut : ∀ B D, ∃ K : ℕ, ∀ y, S.degree y ≤ B → ∀ V, S.cut D V → ¬ S.points y ⊆ V →
    ∃ s : Finset Z, s.card ≤ K ∧ (∀ t ∈ s, dim t < S.dim y ∧ degree t ≤ K) ∧
      ∀ x ∈ S.points y, x ∈ V → ∃ t ∈ s, x ∈ points t
  bounded : ∃ n : ℕ, ∀ y, S.dim y ≤ n

namespace Pieces

variable (G : Pieces S Z)

def Cover (z : Z) (K : ℕ) (s : Finset Y) : Prop :=
  s.card ≤ K ∧ (∀ y ∈ s, S.degree y ≤ K ∧ S.dim y ≤ G.dim z) ∧
    ∀ x ∈ G.points z, ∃ y ∈ s, x ∈ S.points y

private theorem flatten {s : Finset Z} {k K : ℕ} (hs : s.card ≤ k)
    (h : ∀ z ∈ s, ∃ t, G.Cover z K t) :
    ∃ u : Finset Y, u.card ≤ k*K ∧
      (∀ y ∈ u, S.degree y ≤ K ∧ ∃ z ∈ s, S.dim y ≤ G.dim z) ∧
      ∀ z ∈ s, ∀ x ∈ G.points z, ∃ y ∈ u, x ∈ S.points y := by
  have hh (z : Z) : ∃ t, z ∈ s → G.Cover z K t := by
    by_cases hz : z ∈ s
    · exact ⟨_,fun _ ↦ (h z hz).choose_spec⟩
    exact ⟨∅,fun hz' ↦ (hz hz').elim⟩
  choose t ht using hh
  refine ⟨s.biUnion t,card_biUnion_le.trans ?_,?_,?_⟩
  · calc
      _ ≤ ∑ _z ∈ s, K := sum_le_sum fun z hz ↦ (ht z hz).1
      _ = s.card * K := by rw [sum_const, smul_eq_mul]
      _ ≤ k*K := Nat.mul_le_mul_right K hs
  · intro y hy
    obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨hd,hr⟩ := (ht z hz).2.1 _ hy'
    exact ⟨hd,z,hz,hr⟩
  intro z hz x hx
  obtain ⟨y,hy,hx'⟩ := (ht z hz).2.2 x hx
  exact ⟨y,mem_biUnion.mpr ⟨z,hz,hy⟩,hx'⟩

/-- Each descent branch terminates by dimension. Taking bounds before
the component is chosen ensures uniformity over the moving supports. -/
theorem descend (n B : ℕ) :
    ∃ K, ∀ z, G.dim z < n → G.degree z ≤ B → ∃ s, G.Cover z K s := by
  induction n generalizing B with
  | zero => exact ⟨0,fun z hz ↦ (Nat.not_lt_zero _ hz).elim⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := G.bezout B
    obtain ⟨K,hK⟩ := ih k
    refine ⟨B+1+K+k*K,?_⟩
    intro z hz hd
    rcases G.conjugate z with ⟨y,hr,hd',he⟩ | ⟨z',hp,hd',he⟩
    · refine ⟨{y},by rw [card_singleton]; omega,?_,?_⟩
      · intro u hu
        obtain rfl := mem_singleton.mp hu
        exact ⟨by omega,hr.le⟩
      exact fun x hx ↦ ⟨y,mem_singleton_self _,by rwa [he]⟩
    obtain ⟨s,hs,hs',hs''⟩ := hk z z' hp hd (hd'.trans_le hd)
    obtain ⟨u,hu,hu',hu''⟩ := G.flatten hs (K := K) fun t ht ↦
      hK _ ((hs' _ ht).1.trans_le (Nat.lt_succ_iff.mp hz)) (hs' _ ht).2
    refine ⟨u,by omega,?_,?_⟩
    · intro y hy
      obtain ⟨hh,t,ht,hh'⟩ := hu' y hy
      exact ⟨by omega,hh'.trans (hs' t ht).1.le⟩
    intro x hx
    obtain ⟨t,ht,hx'⟩ := hs'' x hx (he hx)
    exact hu'' t ht x hx'

/-- A uniform bound even when a geometric cut contains the entire
rational trace. The pieces of that cut need not descend individually. -/
theorem cover_pieces (G : Pieces S Z) (k : ℕ) :
    ∃ L, ∀ (y : Y) (V : Set P) (s : Finset Z), s.card ≤ k →
      (∀ z ∈ s, G.dim z < S.dim y ∧ G.degree z ≤ k) →
      (∀ x ∈ S.points y, x ∈ V → ∃ z ∈ s, x ∈ G.points z) →
      S.Cover y L V := by
  obtain ⟨n,hn⟩ := G.bounded
  obtain ⟨K,hK⟩ := G.descend n k
  refine ⟨K+k*K,?_⟩
  intro y V s hs hs' hs''
  obtain ⟨u,hu,hu',hu''⟩ := G.flatten hs (K := K) fun z hz ↦
    hK _ ((hs' z hz).1.trans_le (hn y)) (hs' z hz).2
  refine ⟨u,by omega,?_,?_⟩
  · intro t ht
    obtain ⟨hd,z,hz,hr⟩ := hu' t ht
    exact ⟨by omega,hr.trans_lt (hs' z hz).1⟩
  intro x hx hx'
  obtain ⟨z,hz,hxz⟩ := hs'' x hx hx'
  exact hu'' z hz x hxz

theorem decomposition (G : Pieces S Z) : S.Decomposition := by
  intro B D
  obtain ⟨k,hk⟩ := G.cut B D
  obtain ⟨K,hK⟩ := G.cover_pieces k
  refine ⟨K,?_⟩
  intro y hy V hv hp
  obtain ⟨s,hs,hs',hs''⟩ := hk y hy V hv hp
  exact hK y V s hs hs' hs''


end Pieces
end BeyondBox.MovingSupports

end
