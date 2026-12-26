module

public import BeyondBox.Mixed.Norm
public import BeyondBox.Sparse.Sets

/-!
# One vector block in the sparse comparison

The accepted locus records both the equations and the path test.
Vanishing on the nonzero norm level automatically gives the latter.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.Curves
open scoped Classical

namespace BeyondBox.Mixed

variable {p d k : ℕ} [Fact p.Prime] {t : ZMod p} {f : Polynomial (ZMod p)}
  {D : Type*} [Fintype D] [DecidableEq D] {ε A C : ℝ}

abbrev One (D : Type*) (_ : Unit) := D

def family (d : ℕ) : Family (One (Fin d)) := fun p _ R =>
  ∃ F : Equations (Fin d) p, (∀ Q ∈ F, Q.totalDegree ≤ d) ∧
    ∀ k z, R k z ↔ Root F (z ()) ∧ Rigid F k (z ())

def support (d : ℕ) := BoxMoments.Grid.simplex Unit d

def price (d : ℕ) := (d : ℝ)⁻¹

def Fibre (e : Fin d ≃ f.rootSet (Closure p)) (t : ZMod p)
    (_k : ℕ) (z : Values (One (Fin d)) p) := norm e (z ()) = algebraMap (ZMod p) (Closure p) t

theorem decreasing (d : ℕ) : Decreasing (family d) := by
  rintro p hp R ⟨F,_,h⟩ k l hkl z hz
  obtain ⟨hr,hu⟩ := (h _ _).mp hz
  exact (h _ _).mpr ⟨hr,fun u h' => hu u
    ⟨fun i => (h'.1 i).trans hkl,h'.2⟩⟩

theorem degree_support (hd : 0 < d) : Degree (support d) d :=
  ⟨hd,fun _ he => BoxMoments.Grid.mem_simplex.mp he,(BoxMoments.Grid.simplex_window hd).axes⟩

theorem admissible_price (d : ℕ) : Admissible (support d) (fun _ => price d) := by
  refine ⟨fun _ => by unfold price; positivity,fun e he => ?_⟩
  have hl := BoxMoments.Grid.mem_simplex.mp he
  rw [← sum_mul,← Nat.cast_sum,price,← div_eq_mul_inv]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hl) (by positivity)

theorem accepted (e : Fin d ≃ f.rootSet (Closure p)) (ht : t ≠ 0) :
    family d p (Fibre e t) := by
  obtain ⟨Q,hd,hQ⟩ := model e t
  refine ⟨[Q],by simpa,fun k z => ?_⟩
  have hr : Rigid [Q] k (z ()) :=
    fun u hu => norm_rigid e hQ ht u (hu.2.2 _ (List.mem_singleton.mpr rfl))
  simp only [Fibre,hr,and_true,Root,List.mem_singleton,forall_eq,norm_level e hQ]

abbrev Estimate (D : Type*) [Fintype D] [DecidableEq D] (d k : ℕ) (ε A : ℝ) :=
  GridEstimate (One D) (family d) (support d) ε k A (fun _ _ => True)

end BeyondBox.Mixed
