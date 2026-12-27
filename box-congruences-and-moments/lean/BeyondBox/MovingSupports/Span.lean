module

public import BeyondBox.MovingSupports.Evaluation
public import BeyondBox.MovingSupports.Parameter
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# From a moving sample to fixed-dimensional rational spans
-/

@[expose] public section

noncomputable section

open Finset Filter Module Real Matrix
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P Y J : Type} {S : SupportSystem P Y}
    {v : P → J → ℚ} {tests : (P → ℚ) → Prop}
    {A : ℕ → Finset P} {y : ℕ → Y}

/-- The span of unscaled affine evaluation rows. -/
def sampleSpace (v : P → J → ℚ) (T : Finset P) : Submodule ℚ (J → ℚ) :=
  Submodule.span ℚ (v '' (T : Set P))

/-- A bounded family of separating forms recovers a support by pulling
back a single linear subspace under the Veronese map. -/
theorem SupportSystem.Escapes.span (h : S.Escapes A y) (hv : Evaluations v tests)
    (hs : ∀ᶠ i in atTop, ∀ x ∈ A i, x ∈ S.points (y i))
    {D : ℕ} (hc : ∀ f, tests f → S.cut D {x | f x = 0})
    (hf : ∀ i, ∀ x ∉ S.points (y i), ∃ f, tests f ∧
      (∀ z ∈ S.points (y i), f z = 0) ∧ f x ≠ 0) :
    ∀ᶠ i in atTop,
      sampleSpace v (A i) = Submodule.span ℚ (v '' S.points (y i)) ∧
      ∀ x, v x ∈ sampleSpace v (A i) ↔ x ∈ S.points (y i) := by
  filter_upwards [h.vanish D,hs] with i hi hs'
  have he : Interpolates (A i) (S.points (y i)) tests :=
    fun f ht hz x hx ↦ hi _ (hc f ht) hz hx
  have hv' := hv.subspace _ _ hs' he
  refine ⟨hv',fun x ↦ ⟨fun hx ↦ ?_,fun hx ↦ ?_⟩⟩
  · by_contra hn
    obtain ⟨f,ht,hz,hn'⟩ := hf i x hn
    obtain ⟨L,hL⟩ := hv.generate f ht
    have hle : sampleSpace v (A i) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz',rfl⟩
      exact LinearMap.mem_ker.mpr ((hL z).symm.trans (hz z (hs' z hz')))
    exact hn' ((hL x).trans (LinearMap.mem_ker.mp (hle hx)))
  · rw [sampleSpace,hv']
    exact Submodule.subset_span ⟨x,hx,rfl⟩

/-- Clearing each denominator separately leaves the rational span unchanged. -/
theorem clear_space {T : Finset P} (z : P → J → ℚ)
    (hz : ∀ x ∈ T, ∃ c : ℚ, c ≠ 0 ∧ z x = c • v x) :
    sampleSpace z T = sampleSpace v T := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,_,hc⟩ := hz x hx
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x,hx,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,hc,hc'⟩ := hz x hx
  have hh : z x ∈ sampleSpace z T := Submodule.subset_span ⟨x,hx,rfl⟩
  have hr := (sampleSpace z T).smul_mem c⁻¹ hh
  rw [hc',inv_smul_smul₀ hc] at hr
  exact hr

/-- Select an integral row basis from the sample and bound all its
Pluecker minors, with the same constants independently of the sample. -/
theorem basis_minors {T : Finset P} (z : P → J → ℤ) {X C : ℝ}
    (hX : 1 ≤ X) (hC : 0 ≤ C)
    (hz : ∀ x ∈ T, ∃ c : ℚ, c ≠ 0 ∧ (fun j ↦ (z x j : ℚ)) = c • v x)
    (hb : ∀ x ∈ T, ∀ j, |(z x j : ℝ)| ≤ X^C) :
    let d := finrank ℚ (sampleSpace v T)
    ∃ x : Fin d → P, (∀ i, x i ∈ T) ∧
      LinearIndependent ℚ (fun i j ↦ (z (x i) j : ℚ)) ∧
      Submodule.span ℚ (Set.range (fun i j ↦ (z (x i) j : ℚ))) = sampleSpace v T ∧
      ∀ cols : Fin d → J,
        log (max 1 |((Matrix.of fun i j ↦ z (x i) (cols j)).det : ℝ)|) ≤
          log (Fintype.card (Equiv.Perm (Fin d))) + d * (C*log X) := by
  intro d
  let w (x : P) (j : J) := (z x j : ℚ)
  let t (x : T) := w x
  obtain ⟨I,f,hf,hsp,hli⟩ := exists_linearIndependent' ℚ t
  let : Fintype I := Fintype.ofInjective f hf
  have hs : Submodule.span ℚ (Set.range (t ∘ f)) = sampleSpace v T := by
    rw [hsp,← clear_space w hz,sampleSpace,Set.image_eq_range]
    rfl
  have hc : Fintype.card I = d := (finrank_span_eq_card hli).symm.trans (congrArg
    (fun V : Submodule ℚ (J → ℚ) ↦ finrank ℚ V) hs)
  let e := (Fintype.equivFinOfCardEq hc).symm
  let x (i : Fin d) : P := f (e i)
  have hx (i) : x i ∈ T := (f (e i)).property
  refine ⟨x,hx,hli.comp e e.injective,?_,fun cols ↦ ?_⟩
  · change Submodule.span ℚ (Set.range ((t ∘ f) ∘ e)) = _
    rw [e.surjective.range_comp,hs]
  simpa only [Fintype.card_fin] using
    (minor_height (fun i ↦ z (x i)) cols hX hC (fun i j ↦ hb _ (hx i) j))

/-- A generic sequence in one fixed-dimensional Grassmannian.
The bounded decomposition models for its closed subsets are supplied
independently of the input sequence. -/
theorem one_family [Fintype J] {Z : Type}
    (model : ∀ d : ℕ, d ≤ Fintype.card J →
      SupportSystem {W : Submodule ℚ (J → ℚ) // finrank ℚ W = d} Z)
    (v : P → J → ℚ) (A : ℕ → Finset P) :
    ∃ (d : ℕ) (hd : d ≤ Fintype.card J) (u : ℕ → ℕ) (z : Z)
      (t : ℕ → {W : Submodule ℚ (J → ℚ) // finrank ℚ W = d}),
      StrictMono u ∧ (∀ i, (t i).val = sampleSpace v (A (u i))) ∧
      (model d hd).DenseSequence t z := by
  let W (i : ℕ) := sampleSpace v (A i)
  have h (i) : finrank ℚ (W i) ≤ Fintype.card J :=
    (W i).finrank_le.trans_eq (Module.finrank_pi ℚ)
  obtain ⟨u,hu,d,hd⟩ := constant_dimension (fun i ↦ finrank ℚ (W i)) _ h
  have hle : d ≤ Fintype.card J := (hd 0).symm.trans_le (h _)
  let t (i : ℕ) : {W : Submodule ℚ (J → ℚ) // finrank ℚ W = d} := ⟨W (u i),hd i⟩
  obtain ⟨w,z,hw,hw'⟩ := (model d hle).dense_subsequence t
  exact ⟨d,hle,u ∘ w,z,t ∘ w,hu.comp hw,fun _ ↦ rfl,hw'⟩

end BeyondBox.MovingSupports
