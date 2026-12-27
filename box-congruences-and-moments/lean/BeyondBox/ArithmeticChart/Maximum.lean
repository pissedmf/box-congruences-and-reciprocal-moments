module

public import BeyondBox.ArithmeticChart.Gram

/-!
# Attainment of the determinant maximum
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory
open scoped Classical

namespace BeyondBox.ArithmeticChart


variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Finite W] (h : Widths ι)
  (a : (ι → ℤ) →+ W)

omit [Finite W] in
/-- Within each residue direction, least squared covolume is attained. -/
theorem least_covolume (T : AddSubgroup W)
    (ht : ∃ U : Submodule ℝ (Space ι), IsZLattice ℝ (h.lattice U) ∧ h.direction U a = T) :
    ∃ U : Submodule ℝ (Space ι), IsZLattice ℝ (h.lattice U) ∧ h.direction U a = T ∧
      ∀ V : Submodule ℝ (Space ι), IsZLattice ℝ (h.lattice V) → h.direction V a = T →
        ZLattice.covolume (h.lattice U) volume ≤ ZLattice.covolume (h.lattice V) volume := by
  let D := ((sideProduct h : ℝ)^2)^Fintype.card ι
  have hp : 0 < D := by
    have := denominator_pos h
    unfold D
    positivity
  let P := fun n : ℕ => ∃ U : Submodule ℝ (Space ι), IsZLattice ℝ (h.lattice U) ∧
    h.direction U a = T ∧ D * (ZLattice.covolume (h.lattice U) volume)^2 = n
  have hx : ∃ n, P n := by
    obtain ⟨U,hU,he⟩ := ht
    obtain ⟨n,hn⟩ := discrete_covolumes h U
    exact ⟨n,U,hU,he,hn⟩
  obtain ⟨U,hU,he,hN⟩ := Nat.find_spec hx
  refine ⟨U,hU,he,?_⟩
  intro V hV hf
  obtain ⟨m,hm⟩ := discrete_covolumes h V
  have hh : (Nat.find hx : ℝ) ≤ m := Nat.cast_le.mpr (Nat.find_min' hx ⟨V,hV,hf,hm⟩)
  rw [← hN,← hm] at hh
  exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ hp).mp hh)
    (ZLattice.covolume_pos (h.lattice V) volume).le

/-- The maximum in the comparison of local counts and determinant degrees
exists for every real weight. -/
theorem score_maximum (t : ℝ) :
    ∃ U : Submodule ℝ (Space ι), IsZLattice ℝ (h.lattice U) ∧
      ∀ V : Submodule ℝ (Space ι), IsZLattice ℝ (h.lattice V) → h.score V a t ≤ h.score U a t := by
  let T := {T : AddSubgroup W // ∃ U : Submodule ℝ (Space ι),
    IsZLattice ℝ (h.lattice U) ∧ h.direction U a = T}
  let := Fintype.ofFinite T
  obtain ⟨V,hV,_⟩ := h.phi_le a 0 (le_refl 0) zero_le_one
  have hne : (univ : Finset T).Nonempty := ⟨⟨_,V,hV,rfl⟩,mem_univ _⟩
  choose U hU he hm using fun i : T => least_covolume h a i i.property
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => h.score (U j) a t) hne
  refine ⟨U i,hU i,?_⟩
  intro X hX
  let j : T := ⟨_,X,hX,rfl⟩
  refine le_trans ?_ (hi j (mem_univ _))
  unfold Widths.score
  rw [he j]
  exact one_div_le_one_div_of_le
    (mul_pos (Lattice.charge_pos _ _) (ZLattice.covolume_pos _ _))
    (mul_le_mul_of_nonneg_left (hm j X hX rfl) (Lattice.charge_pos _ _).le)

end BeyondBox.ArithmeticChart
