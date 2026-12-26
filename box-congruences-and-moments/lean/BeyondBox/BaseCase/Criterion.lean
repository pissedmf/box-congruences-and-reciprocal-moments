module

public import BeyondBox.BaseCase.Chart

/-!
# Interpreting the chart over the algebraic closure
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Specialization MvPolynomial Systems

omit [DecidableEq ι] in
theorem rigid_iff {Γ : Finset (ι → ℕ)} {k : Type*} [Field k]
    (φ : Witness.Base Γ →+* k) (K : ℕ) :
    ¬Witness.Admits φ K ↔ ∀ u : ι → Polynomial k,
      (∀ i, (u i).natDegree ≤ K) → (∀ i, (u i).eval 0 = Witness.point φ i) →
      (∀ j, Witness.eqn φ j u = 0) → ∀ i, (u i).natDegree = 0 := by
  constructor
  · intro h u hd h₀ he i
    let a : Path.Slots ι K → k := fun j => (u j.1).coeff j.2.val
    have ha : Path.paths a = u := Path.paths_surjective u hd
    rw [← ha]
    apply (Path.paths_constant _ _).mpr
    intro j
    by_contra hn
    exact h ⟨a,⟨fun l => (Polynomial.coeff_zero_eq_eval_zero _).trans (h₀ l),
      fun e => by rw [ha];exact he e⟩,⟨i,j⟩,hn⟩
  rintro h ⟨a,ha,j,hj⟩
  have h₀ (i) : (Path.paths a i).eval 0 = Witness.point φ i := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,show 0 = (0 : Fin (K+1)).val from rfl,
      Path.paths_coeff,ha.initial]
  exact hj ((Path.paths_constant _ _).mp
    (h (Path.paths a) (Path.paths_degree a) h₀ ha.roots j.1) j.2)

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem pass_iff (c : L.chart.Param → ZMod p) (s : Values W p) :
    L.chart.Pass c K s ↔ (∀ j, Cluster.value (L.decode c) j (L.read s) = 0) ∧
      ¬Witness.Admits ((algebraMap (ZMod p) (Curves.Closure p)).comp
        (Cluster.params (L.decode c) (L.read s))) K := by
  rw [L.pass,Witness.criterion]
  simp only [RingHom.comp_apply,map_ne_zero_iff _ (algebraMap (ZMod p) (Curves.Closure p)).injective]

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem decreasing_chart : Decreasing L.chart.family := by
  rintro p hp _ ⟨c,rfl⟩ k l hkl s hs
  rw [L.pass_iff,rigid_iff] at hs ⊢
  exact ⟨hs.1,fun u hu => hs.2 u (fun i => (hu i).trans hkl)⟩

end Layout

end BeyondBox.BaseCase
