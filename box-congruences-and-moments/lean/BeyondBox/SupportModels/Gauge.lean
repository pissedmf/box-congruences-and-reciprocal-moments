module

public import BeyondBox.SupportModels.Local
public import BeyondBox.SupportModels.Exterior
public import BeyondBox.SupportModels.Average

/-!
# Summing local determinant norms over all geometric lifts
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open Matrix Module

namespace Local

variable {D W : Type*} [Fintype D] [Fintype W] {p e : ℕ} [Fact p.Prime] [NeZero e]
  {h g : Widths D} {t s C : ℝ} {z : Fin e → ℝ} {bad : Finset ℕ}
  {y : (D → ℤ) → W → ℤ} {a : (D → ℤ) →+ (W → ZMod p)}

/-- The rational basis is common to all lifts. In the local height decomposition,
the support of the remaining finite terms may depend on the tuple. -/
structure Gauge (h g : Widths D) (y : (D → ℤ) → W → ℤ)
    (p : ℕ) (t s : ℝ) (z : Fin e → ℝ) (bad : Finset ℕ) (C : ℝ) where
  U : Submodule ℝ (Space D)
  [full : IsZLattice ℝ (h.lattice U)]
  d : ℕ
  m : ℕ
  B : Basis (Fin d) ℤ (h.lattice U)
  A : Matrix W (Fin m) ℤ
  independent : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col
  size : ℝ
  pos : 0 < size
  minor : ∀ (u : Fin d → D) (w : Fin m ↪ W),
    |(Exterior.coord (fun j => g.scale (h.digits U (B j))) u).det *
      ((Int.castRingHom ℝ).mapMatrix (A.submatrix w id)).det| ≤ size
  place : Fin e → Place h U y p t s
  arch : Fin e → ℝ
  comparison : ∀ i, arch i ≤ C - Real.log size
  rest : Finset ℕ
  other : Fin e → ℕ → ℝ
  integral : ∀ i l, l ∉ bad → other i l ≤ 0
  compact : ∀ i l, l ∈ bad → other i l ≤ C
  identity : ∑ i, z i = ∑ i, (arch i + Real.log ((place i).norm (place i).M.det)
    + ∑ l ∈ rest, other i l)

attribute [instance] Gauge.full

namespace Gauge

variable (Q : Gauge h g y p t s z bad C)

omit [Fact p.Prime] [NeZero e] [Fintype W] in
theorem excess (hc : 0 ≤ C) (i : Fin e) :
    ∑ l ∈ Q.rest, Q.other i l ≤ bad.card * C := by
  calc
    _ ≤ ∑ l ∈ Q.rest, if l ∈ bad then C else 0 := by
      refine sum_le_sum fun l _ => ?_
      split
      · exact Q.compact i l ‹_›
      exact Q.integral i l ‹_›
    _ = ((Q.rest ∩ bad).card:ℝ)*C := by
      rw [← sum_filter]
      simp [filter_mem_eq_inter]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) hc

def infinity (hg : ∀ i, g.side i ≤ h.side i) : Joint.AtInfinity h Q.U W where
  d := Q.d
  a := Q.m
  B := Q.B
  A := Q.A
  independent := Q.independent
  g := g
  width := hg
  size := Exterior.upper D * Q.size
  test f hf w := by
    refine ⟨0,?_⟩
    rw [det_fromBlocks_zero₂₁]
    have hd : Q.d ≤ Fintype.card D := by
      have he : finrank ℝ Q.U = Q.d :=
        (finrank_eq_card_basis (Q.B.ofZLatticeBasis ℝ _)).trans (Fintype.card_fin _)
      rw [← he]
      exact Q.U.finrank_le.trans_eq finrank_euclideanSpace
    exact (Exterior.bound _ f hf Q.pos.le (fun u => Q.minor u w)).trans
      (mul_le_mul_of_nonneg_right (Exterior.factor_le hd) Q.pos.le)

def frame (hc : 0 ≤ C) (hg : ∀ i, g.side i ≤ h.side i)
    (hy : ∀ x i, (y x i : ZMod p) = a x i) (hs : s = (p:ℝ)⁻¹) :
    Joint.Frames h a t (Mean.avg z) (C + Real.log (Exterior.upper D) + bad.card * C) where
  U := Q.U
  count := e
  w _ := (e:ℝ)⁻¹
  positive _ := by positivity
  total := Mean.total
  arch _ := Q.infinity hg
  finite i := (Q.place i).finite hy hs
  evaluate := by
    let v (i : Fin e) := Real.log ((Q.place i).norm (Q.place i).M.det) - Real.log (Exterior.upper D * Q.size)
    change Mean.avg z ≤ C + Real.log (Exterior.upper D) + bad.card * C + Mean.avg v
    have he : Mean.avg z = Mean.avg (fun i => Q.arch i +
        Real.log ((Q.place i).norm (Q.place i).M.det) + ∑ l ∈ Q.rest, Q.other i l) := by
      rw [Mean.avg,Mean.avg,← mul_sum,← mul_sum,Q.identity]
    have hb (i) : Q.arch i + Real.log ((Q.place i).norm (Q.place i).M.det) +
        (∑ l ∈ Q.rest, Q.other i l) ≤ C + Real.log (Exterior.upper D) + bad.card * C + v i := by
      unfold v
      have hD : 0 < Exterior.upper D := by unfold Exterior.upper; positivity
      rw [Real.log_mul hD.ne' Q.pos.ne']
      linarith only [Q.comparison i,Q.excess hc i]
    rw [he]
    simpa only [Mean.add,Mean.constant] using Mean.mono hb

end Gauge

end Local

end BeyondBox.SupportModels
