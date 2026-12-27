module

public import BeyondBox.MomentGeometry.Detect

/-!
# The dimension bound after all higher-order cuts
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Normalization BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

variable {ι F α : Type*} [Fintype ι] [DecidableEq ι]
  {k : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  {Λ : Finset (ι → ℕ)} {K N R : ℕ} {S : Fin R → Site k F α Λ K N}
  {d : Λ → ℕ} {θ v : ℝ} {r : ℚ} {μ : ι → ℝ}

abbrev ScalarMotion (S : Fin R → Site k F α Λ K N) (v : ℝ) (μ : ι → ℝ) :=
  BeyondBox.Contact.Motion S id (fun _ => v) μ

omit [DecidableEq ι] [IsAlgClosed k] in
theorem finite (T : ScalarMotion S v μ) :
    {z ∈ MvPolynomial.zeroLocus k T.D.ideal | (∀ a, MvPolynomial.eval z (T.D.equations a) = 0) ∧
      ∀ j i, MvPolynomial.eval z (T.coord j i) =
        MvPolynomial.eval T.D.origin (T.coord j i)}.Finite := by
  apply T.finite.subset
  rintro z ⟨hz,he,hb⟩
  refine ⟨⟨hz,he⟩,fun j => (T.A j).kernel ?_⟩
  rw [← T.affine z ⟨hz,he⟩ j]
  funext i
  simp [center,hb]

abbrev Added (S : Site k F α Λ K N) (d : Λ → ℕ) (θ : ℝ) :=
  Cuts S d θ ⊕ Normalization.Tests S

set_option maxHeartbeats 850000 in
theorem height (hr : Rates θ r v) (P : Buffer Λ K N θ r v)
    (T : ScalarMotion S v μ) (hs : ∀ j, Supports (S j) d) :
    T.D.dimension ≤ ((T.D.count + ∑ j, Fintype.card (Added (S j) d θ) : ℕ) : ℕ∞) := by
  choose C hC using fun j => compatible (hs j)
  let m : (Σ j, Fin (S j).s) → ℕ := fun u => (S u.1).m u.2
  obtain ⟨l,e,hl,hex⟩ := steps (m := m) (show 0 < r by exact_mod_cast hr.rpos)
    (fun u => (S u.1).pos u.2)
  let e' j (p : Fin (S j).s) := e ⟨j,p⟩
  let σ := Fin T.D.vars
  let b := T.coord
  let x := T.D.origin
  let W := Fin T.D.count ⊕ (Σ j, Added (S j) d θ)
  let equations : W → Polynomial (Normalization.Ring σ k) :=
    Sum.elim (Polynomial.C ∘ T.D.equations) fun w =>
      Sum.elim (Polynomial.C ∘ cut (C w.1) x (b w.1))
        (Normalization.test (C w.1) (e' w.1) (center x (b w.1))) w.2
  have hc (i : W) : sectionMap x (equations i) = 0 := by
    rcases i with i|⟨j,i|i⟩
    · change Polynomial.map (MvPolynomial.eval x) (Polynomial.C (T.D.equations i)) = 0
      rw [Polynomial.map_C,T.D.fixed,map_zero]
    · change Polynomial.map (MvPolynomial.eval x) (Polynomial.C (cut (C j) x (b j) i)) = 0
      rw [Polynomial.map_C,cut_zero,map_zero]
    exact test_zero _ _ _ (center_zero x (b j)) _
  by_contra! hh
  obtain ⟨G,hG⟩ := generate T.D.through equations hc (by
    rwa [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma])
  have he (a) : G.a (T.D.equations a) = 0 := hG (.inl a)
  have move := moves G T.coord T.D.equations he (finite T)
  obtain ⟨D,hf,ht,j,hy,hu⟩ := select G T.coord move hl
  have hx : OnLocus (S j).locus G.constants (G.a ∘ b j) := by
    refine G.on_locus _ fun z hz => ?_
    obtain ⟨hi,hz'⟩ := G.family T.D.equations he z hz
    exact T.test z ⟨hi,hz'⟩ j
  have h₀ : OnLocus (S j).locus G.constants (G.constants ∘ (S j).initial) := by
    have hi : (S j).initial ∈ (S j).locus := by
      rw [← T.origin]
      exact T.test _ T.D.mem j
    intro Q hQ
    have h := congrArg G.constants (hQ _ hi)
    rw [map_zero] at h
    change G.constants (MvPolynomial.eval₂ (RingHom.id k) _ _) = 0 at h
    rw [MvPolynomial.eval₂_comp_left] at h
    exact h
  have hm : OnLocus (LinearMap.range (T.A j).project : Set _) G.constants
      (G.a ∘ center x (b j)) := by
    refine G.on_locus _ fun z hz => ?_
    obtain ⟨hi,hz'⟩ := G.family T.D.equations he z hz
    exact ⟨T.δ j z,(T.affine z ⟨hi,hz'⟩ j).symm⟩
  refine blocked hr P G hf (T.origin j) (hC j) h₀ hx
    (fun a => hG (.inr ⟨j,.inl a⟩)) hy hu (T.A j) hm (fun p => G.t^(e' j p))
    (fun p => hex _ _ _ ht ⟨j,p⟩) ?_
  intro p l i
  have h : G.f (Normalization.test (C j) (e' j) (center x (b j)) ⟨p,l,i⟩) = 0 :=
    hG (.inr ⟨j,.inr ⟨p,l,i⟩⟩)
  rw [test_map] at h
  exact h

end BeyondBox.MomentGeometry.Contact
