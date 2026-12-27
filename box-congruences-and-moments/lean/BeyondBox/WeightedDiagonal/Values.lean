module

public import BeyondBox.WeightedDiagonal.Curves
public import BeyondBox.WeightedDiagonal.Clean

/-!
# Distinct weighted values in arbitrary degree
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter OAI.NumberTheory.Vojta
variable {k : ℕ} {α : Type}

/-- A fixed algebraic condition can be discarded after the sieve. -/
theorem proper_sparse {W : Set (Point k)} (hw : Proper W)
    (B : ℝ → Finset (Point k)) (K : ℕ)
    (hb : ∀ᶠ H : ℝ in atTop, ∀ x ∈ B H, InBox (weight k) K H x) :
    Sparse k (fun H => (B H).filter fun x => x ∈ W) := by
  obtain ⟨P,hP,hz⟩ := hw
  intro c hc
  obtain ⟨L,_,h⟩ := cluster (weight_sum k) (weight_pos k) K 0 0 hc hP (fun _ => 1)
  filter_upwards [hb,h] with H hB hcl
  by_contra! hn
  obtain ⟨_,_,_,_,x,hx,_,he⟩ := hcl ((B H).filter fun x => x ∈ W) hn
    (fun x h' => ⟨hB _ (mem_filter.mp h').1,by decide,by simp⟩)
  have hx' : (fun _ : Fin 1 => x 0) = x := by
    funext i
    exact congrArg x (Subsingleton.elim _ _)
  apply he
  rw [← hx']
  exact hz _ (mem_filter.mp (hx 0).1).2

/-- Geometric and finite-place data for the choice of box. -/
structure ParameterBox (R : Point k → α) (norm : α → ℕ) (c₁ c₂ : ℝ) where
  B : ℝ → Finset (Point k)
  K : ℕ
  sieve : SieveData B (norm ∘ R)
  size : ∀ᶠ H : ℝ in atTop, ∀ x ∈ B H,
    InBox (weight k) K H x ∧ 0 < norm (R x) ∧
    c₁ * H^(9*k) ≤ (norm (R x) : ℝ) ∧ (norm (R x) : ℝ) ≤ c₂ * H^(9*k)
  models : ∀ t : ℕ, 1 ≤ t → Nonempty (Resolution sieve.screened (norm ∘ R) t)
  twists : TwistData R (norm ∘ R)

variable {R : Point k → α} {norm : α → ℕ} {c₁ c₂ : ℝ}

/-- The power 5k is retained for distinct nonzero values, even after
discarding the fixed low-genus locus. -/
theorem weighted_values (v : TruncatedHeightInequality) (hk : 1 ≤ k)
    (D : ParameterBox R norm c₁ c₂) (Good : ℝ → α → Prop)
    (hgood : ∀ᶠ H : ℝ in atTop, ∀ x ∈ D.B H, D.sieve.Clean x → Good H (R x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, ∃ S : Finset α,
      c * H^(5*k) ≤ (S.card : ℝ) ∧ ∀ r ∈ S, c₁ * H^(9*k) ≤ (norm r : ℝ) ∧
        (norm r : ℝ) ≤ c₂ * H^(9*k) ∧ Good H r := by
  obtain ⟨W,hW,b,hb⟩ := uniform_twists v D.twists
  obtain ⟨c,hc,h⟩ := D.sieve.clean_many v hk D.K (C := c₂)
    (D.size.mono fun H hs x hx =>
      ⟨(hs x hx).1,(hs x hx).2.1,(hs x hx).2.2.2⟩) D.models
  have hsparse := proper_sparse hW D.B D.K
    (D.size.mono fun H hs x hx => (hs x hx).1) (c/2) (by positivity)
  refine ⟨c/2/(b+1 : ℝ),by positivity,?_⟩
  filter_upwards [h,hsparse,D.size,hgood] with H h₁ h₂ hs hg
  let E := ((D.B H).filter D.sieve.Clean).filter fun x => x ∉ W
  have hi (x) (hx : x ∈ E) : x ∈ D.B H ∧ D.sieve.Clean x ∧ x ∉ W := by
    obtain ⟨hE,hw⟩ := mem_filter.mp hx
    exact ⟨(mem_filter.mp hE).1,(mem_filter.mp hE).2,hw⟩
  refine ⟨E.image R,?_,?_⟩
  · have hE : ((D.B H).filter D.sieve.Clean).card ≤
        E.card + ((D.B H).filter fun x => x ∈ W).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro x hx
      by_cases hw : x ∈ W
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,hw⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hw⟩)
    have hM : E.card ≤ (b+1) * (E.image R).card := by
      refine card_le_mul_card_image E _ fun y _ => Nat.le_succ_of_le ?_
      refine hb y _ ?_
      intro x hx
      obtain ⟨h',hy⟩ := mem_filter.mp hx
      exact ⟨(hs _ (hi _ h').1).2.1,hy,(hi _ h').2.2⟩
    have hu : c/2 * H^(5*k) ≤ (E.card : ℝ) := by
      have h' := (Nat.cast_le (α := ℝ)).mpr hE
      rw [Nat.cast_add] at h'
      linarith only [h₁,h₂,h']
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (b+1 : ℝ)]
    exact hu.trans (by exact_mod_cast hM)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨hB,hC,_⟩ := hi _ hx
    exact ⟨(hs _ hB).2.2.1,(hs _ hB).2.2.2,hg x hB hC⟩

end BeyondBox.WeightedDiagonal
