module

public import BeyondBox.BaseCase.Structured
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Attainment of the sparse minimum over real weights
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.ArithmeticChart

theorem continuous_phi {α W : Type*} [AddCommGroup W] [Finite W]
    (A : Finset α) (f : α → W) : Continuous (phi A f) := by
  let := Fintype.ofFinite (AddSubgroup W × W)
  apply Continuous.finset_sup'_apply (s := univ) (f := fun c : AddSubgroup W × W =>
    fun t : ℝ => ((slice A f c.1 c.2).card : ℝ) / Lattice.charge c.1 t) univ_nonempty
  intro c _
  apply Continuous.div continuous_const _ (fun t => (Lattice.charge_pos _ _).ne')
  exact continuous_const.rpow continuous_id (fun _ =>
    Or.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Finset (ι → ℕ)} {d : ℕ}
  {D W : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (W i)]
  {p : ℕ} [Fact p.Prime]

theorem compact_weights (h : Degree Λ d) : IsCompact {θ | Admissible Λ θ} := by
  have hc : IsClosed {θ | Admissible Λ θ} := by
    change IsClosed ({θ : ι → ℝ | ∀ i, 0 ≤ θ i} ∩
      {θ | ∀ e ∈ Λ, ∑ i, (e i : ℝ) * θ i ≤ 1})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro e
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro _
      apply isClosed_le _ continuous_const
      exact continuous_finsetSum univ fun i _ => continuous_const.mul (continuous_apply i)
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hc
  exact fun _ ha => ⟨ha.1,unit_cap h.2.2 ha⟩

theorem minimum (h : Degree Λ d) (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
    ∃ θ, Admissible Λ θ ∧ ∀ η, Admissible Λ η → f θ ≤ f η := by
  have hn : {θ | Admissible Λ θ}.Nonempty :=
    ⟨0,fun _ => le_rfl,fun _ _ => by simp⟩
  obtain ⟨θ,hθ,ht⟩ := (compact_weights h).exists_isMinOn hn hf.continuousOn
  exact ⟨θ,hθ,fun _ hη => ht hη⟩

theorem shape_min (h : Degree Λ d) (S : Sets W p) :
    ∃ θ, Admissible Λ θ ∧ ∀ η, Admissible Λ η → shape S θ ≤ shape S η := by
  apply minimum h
  exact continuous_finsetProd univ fun i _ =>
    (continuous_phi (S i) id).comp (continuous_apply i)

theorem grid_min (h : Degree Λ d) (s : ∀ i, Widths (D i)) (a : Maps D W p) :
    ∃ θ, Admissible Λ θ ∧ ∀ η, Admissible Λ η → flatProduct s a θ ≤ flatProduct s a η := by
  apply minimum h
  exact continuous_finsetProd univ fun i _ =>
    (continuous_phi (s i).grid (a i)).comp (continuous_apply i)

end BeyondBox.ArithmeticChart
