module

public import BeyondBox.MovingSupports.Endpoint
public import BeyondBox.MovingSupports.Geometric

/-!
# Specializing independent-coordinate and bounded-degree geometric inputs
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P Y : Type} {N : ℕ} {S : SupportSystem P Y}
    {y : ℕ → Y} {X : ℕ → ℝ} {a b : ℝ} {A : ℕ → Finset P}
    {degree : ℕ → (P → ℚ) → Prop}
    {transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop}

/-- Uniform escape rules out even those proper geometric cuts that
might a priori contain every rational point of the moving support. -/
theorem SupportSystem.GeometricEscape.avoid (he : S.GeometricEscape A y)
    (K : ℕ) :
    ∀ᶠ i in atTop, ∀ V : Set P, S.Cover (y i) K V → ∃ x ∈ A i, x ∉ V := by
  filter_upwards [he K 1 one_pos] with i hi V hv
  by_contra! h
  have hh := hi V hv
  rw [filter_true_of_mem h,one_mul] at hh
  exact hh.false

namespace MovingChart

variable (G : MovingChart X a b A (S.points ∘ y) degree transverse)

/-- Two independent affine coordinates give nontrivial polynomial cuts
of bounded degree. It is enough that those cuts admit the lower-dimensional
decomposition, with no assumption about density on rational traces. -/
def PairCuts (S : SupportSystem P Y) (y : ℕ → Y)
    (G : MovingChart X a b A (S.points ∘ y) degree transverse) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ D K, ∀ᶠ i in atTop,
    ∃ (B : Chart (G.red i) (A i) (window (X i) a b) (X i) G.C)
      (j k : Fin N), ∀ c : Index n → ℚ, c ≠ 0 →
      let f := fun x ↦ ∑ t, c t * mon (B.coord x j) (B.coord x k) t
      degree D f ∧ S.Cover (y i) K {x | f x = 0}

theorem higher_of_cuts (hb : ∀ D, ∃ H : ℕ, 0 < H ∧
      ∀ᶠ i in atTop, Nonempty (Restrictions (S.points (y i)) (degree D) H))
    (hp : PairCuts S y G) (he : S.GeometricEscape A y) : G.Higher := by
  refine ⟨hb,?_⟩
  intro n hn
  obtain ⟨D,K,h⟩ := hp n hn
  refine ⟨D,?_⟩
  filter_upwards [h,he.avoid K,G.sites] with i hi hi' hs
  obtain ⟨B,j,k,ht⟩ := hi
  refine ⟨B,j,k,fun c hc ↦ ?_⟩
  obtain ⟨hd,hv⟩ := ht c hc
  obtain ⟨x,hx,hx'⟩ := hi' _ hv
  exact ⟨hd,x,hs x hx,hx'⟩

/-- A projection to the affine line may be chosen on the reduced
components separately. The fibre cardinality is uniformly bounded. -/
def ProjectedCurve (S : SupportSystem P Y) (y : ℕ → Y)
    (G : MovingChart X a b A (S.points ∘ y) degree transverse) : Prop :=
  (∀ᶠ i in atTop, S.dim (y i) = 1) ∧
  (∀ᶠ i in atTop, Nonempty (Chart (G.red i) (A i) (window (X i) a b) (X i) G.C)) ∧
  ∃ B : ℕ, ∀ᶠ i in atTop, ∀ p ∈ window (X i) a b, ∀ T ⊆ A i,
    (∀ x ∈ T, (G.red i).good p x) →
    (∃ π : (Fin N → ZMod p) → Fin p, ∀ t,
      ((T.image ((G.red i).point p)).filter (fun x ↦ π x = t)).card ≤ B) ∧
    ∀ x ∈ T, ∀ z ∈ T, (G.red i).point p x = (G.red i).point p z →
      (G.red i).tangent p x = (G.red i).tangent p z

theorem curve (hd : S.Decomposition) {B : ℕ} (hy : ∀ i, S.degree (y i) ≤ B)
    (hcut : ∀ D, ∃ K, ∀ f, degree D f → S.cut K {x | f x = 0})
    (h : ProjectedCurve S y G) : G.Curve := by
  obtain ⟨hr,hb,C,hC⟩ := h
  refine ⟨hb,?_,C,?_⟩
  · intro D
    obtain ⟨K,hK⟩ := hcut D
    obtain ⟨L,hL⟩ := hd B K
    refine ⟨L,?_⟩
    filter_upwards [hr,G.sites] with i hi hi' f hf hn
    obtain ⟨x,hx,hx'⟩ := hn
    obtain ⟨s,hs,hs',hs''⟩ := hL _ (hy i) _ (hK _ hf) (fun e ↦ hx' (e hx))
    have hsub : (A i).filter (fun x ↦ f x = 0) ⊆ s.biUnion (S.trace (A i)) := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨t,ht,ht'⟩ := hs'' z (hi' z hz) hz'
      exact mem_biUnion.mpr ⟨t,ht,S.mem_trace.mpr ⟨hz,ht'⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _t ∈ s, 1 := by
        refine sum_le_sum fun t ht ↦ card_le_one.mpr fun _ hu _ hv ↦
          S.singleton t (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
            ((hs' t ht).2.trans_eq hi))) (S.mem_trace.mp hu).2 (S.mem_trace.mp hv).2
      _ ≤ L := by simpa using hs
  filter_upwards [hC] with i hi p hp T hT hg
  obtain ⟨⟨π,hπ⟩,ht⟩ := hi p hp T hT hg
  refine ⟨?_,ht⟩
  let U := T.image ((G.red i).point p)
  let J := fun t ↦ U.filter (fun x ↦ π x = t)
  have hsub : U ⊆ univ.biUnion J :=
    fun x hx ↦ mem_biUnion.mpr ⟨π x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _t : Fin p, C := sum_le_sum fun t _ ↦ hπ t
    _ = C*p := by simp [Nat.mul_comm]

theorem select_of_support (g : Growth X a b A) (hb : Barthe)
    (he : S.GeometricEscape A y) (hd : S.Decomposition)
    {B : ℕ} (hy : ∀ i, S.degree (y i) ≤ B)
    (hcut : ∀ D, ∃ K, ∀ f, degree D f → S.cut K {x | f x = 0})
    (h : G.Curve ∨ ((∀ D, ∃ H : ℕ, 0 < H ∧
       ∀ᶠ i in atTop, Nonempty (Restrictions (S.points (y i)) (degree D) H)) ∧
       PairCuts S y G)) :
    TransverseSelection N X a b A (S.points ∘ y) degree transverse := by
  have hp := (he.escapes hd hy).polynomial hcut
  exact select (G := G) (h.imp_right fun hs ↦ G.higher_of_cuts hs.1 hs.2 he) g hb hp

end MovingChart
end BeyondBox.MovingSupports
