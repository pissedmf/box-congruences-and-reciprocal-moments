module

public import BeyondBox.GranvilleCount.ChartCount

/-!
# The unconditional density laws for a separable polynomial
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {f : ℤ[X]} {n : ℕ} {A : ℕ → ℕ → ℝ}

theorem ComplexSimple.uniform (h : ComplexSimple f) :
    ∃ D : ℕ, ∀ p : ℕ, p.Prime → ∀ s : ℕ, 0 < s → (modRoots f (p^s)).card ≤ D := by
  obtain ⟨C⟩ := h.certificate
  let B := fun p : ℕ ↦ p^(2*C.D.natAbs.factorization p+1)
  refine ⟨f.natDegree + ∑ p ∈ C.D.natAbs.primeFactors, B p, ?_⟩
  intro p hp s hs
  by_cases he : p ∈ C.D.natAbs.primeFactors
  · refine ((C.valuation hp).uniform hp s).trans ?_
    exact (single_le_sum (f := B) (fun _ _ ↦ Nat.zero_le _) he).trans (Nat.le_add_left _ _)
  · have hf := C.simple hp he
    exact ((hf.upper hp hs).trans (hf.prime_bound hp)).trans (Nat.le_add_right _ _)

theorem local_law_uniform (hbase : ∀ p : ℕ, p.Prime → 1/2 ≤ A p 0)
    (hpos : ∀ p : ℕ, p.Prime → ∀ h, 0 ≤ A p h)
    (hanti : ∀ p : ℕ, p.Prime → Antitone (A p))
    (hbound : ∃ D : ℕ, ∀ p : ℕ, p.Prime → ∀ h : ℕ, 0 < h →
      A p h * ((p:ℝ)^h)^2 ≤ D) : LocalLaw A := by
  obtain ⟨D,hD⟩ := hbound
  exact local_law_of_bounds (bad := ∅) (Nat.cast_nonneg D) hbase hpos hanti
    (fun p hp _ ↦ hD p hp) (fun _ ↦ ⟨0, le_rfl, fun _ h ↦ False.elim (notMem_empty _ h)⟩)

theorem line_law (h : ComplexSimple f) : LocalLaw (lineA f) := by
  refine local_law_uniform (fun p hp ↦ ?_) (fun p _ a ↦ lineSystem.prob_nonneg _ _)
    (fun p hp ↦ (line_compatible f).antitone hp) ?_
  · rw [line_base f p hp]
    norm_num
  obtain ⟨D,hD⟩ := h.uniform
  exact ⟨D,fun p hp a ha ↦ (lineA_exact f hp ha).trans_le
    (Nat.cast_le.mpr (hD p hp _ (pos_square ha)))⟩

theorem plane_law (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1)
    (h : ComplexSimple f) : LocalLaw (planeA f n) := by
  refine local_law_uniform (fun p hp ↦ ?_) (fun p _ a ↦ planeSystem.prob_nonneg _ _)
    (fun p hp ↦ (plane_compatible f n).antitone hp) ?_
  · rw [plane_base f n p hp]
    exact base_half hp
  obtain ⟨D,hD⟩ := h.uniform
  obtain ⟨E,hE⟩ := (h.turn hd hd').uniform
  refine ⟨D+E,fun p hp a ha ↦ ?_⟩
  rw [planeA_exact hd hp ha,Nat.cast_add]
  refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans ?_
  exact add_le_add (Nat.cast_le.mpr (hD p hp _ (pos_square ha)))
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (hE p hp _ (pos_square ha))))

theorem line_density (h : ComplexSimple f) : Density (lineDensity .all f) := by
  rw [(line_local f).eq (line_law h) (line_base f)]
  exact (line_law h).density one_pos

theorem plane_density (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1)
    (h : ComplexSimple f) : Density (planeDensity .all f n) := by
  have hA := plane_law hd hd' h
  rw [(plane_local f n).eq hA (plane_base f n)]
  exact hA.density (primitiveMass_pos 1)

end BeyondBox.GranvilleCount
