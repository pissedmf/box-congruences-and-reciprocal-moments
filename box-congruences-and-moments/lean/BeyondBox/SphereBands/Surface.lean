module

public import BeyondBox.SphereBands.Cover
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Why a proper surface on the three-sphere need not be sparse
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

namespace SurfaceExample

variable {N : ℕ}

def q (x : Fin 3 → Fin N) : ℕ := ∑ i, (N + (x i).val)^2

def embed (x : Fin 3 → Fin N) : Fin 4 → ℤ :=
  Fin.cons 0 (fun i => ((N + (x i).val : ℕ) : ℤ))

theorem injective : Function.Injective (embed (N := N)) := by
  intro x y h
  funext i
  have he := congrFun h i.succ
  simp [embed] at he
  exact Fin.ext he

theorem range_q (x : Fin 3 → Fin N) : N^2 ≤ q x ∧ q x ≤ 12*N^2 := by
  constructor
  · apply le_trans _ (single_le_sum (f := fun i => (N + (x i).val)^2)
      (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin 3)))
    exact Nat.pow_le_pow_left (Nat.le_add_right ..) _
  calc
    _ ≤ ∑ _ : Fin 3, (2*N)^2 :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega) _
    _ = 12*N^2 := by simp; ring

theorem many (hN : 1 ≤ N) :
    ∃ (u : ℕ) (B : Finset (Fin 3 → Fin N)), N^2 ≤ u ∧ u ≤ 12*N^2 ∧
      N ≤ 13*B.card ∧ ∀ x ∈ B, q x = u := by
  let S := range (12*N^2+1)
  let B := fun u => (univ : Finset (Fin 3 → Fin N)).filter fun x => q x = u
  obtain ⟨u, _, hm⟩ := exists_max_image S (fun u => (B u).card)
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have hsub : univ ⊆ S.biUnion B := by
    intro x _
    exact mem_biUnion.mpr ⟨q x, mem_range.mpr (Nat.lt_succ_of_le (range_q x).2),
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hcount : N^3 ≤ S.card * (B u).card := by
    have h := ((card_le_card hsub).trans card_biUnion_le).trans
      (sum_le_sum (fun v hv => hm v hv))
    simpa [Fintype.card_fun] using h
  have hs : S.card ≤ 13*N^2 := by
    unfold S
    rw [card_range]
    have hn : 1 ≤ N^2 := one_le_pow₀ hN
    omega
  have hN' : N ≤ 13*(B u).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < N^2 by positivity)
    calc
      N^2*N = N^3 := by ring
      _ ≤ S.card * (B u).card := hcount
      _ ≤ 13*N^2 * (B u).card := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  have hne : (B u).Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have he := (mem_filter.mp hx).2
  have hh := range_q x
  rw [he] at hh
  exact ⟨u, B u, hh.1, hh.2, hN', fun y hy => (mem_filter.mp hy).2⟩

end SurfaceExample

open SurfaceExample in
/-- Even the degree-one coordinate section has linearly many sites along a
sequence of radii. The narrow measurements are essential in dimension four. -/
theorem large_surface (N : ℕ) (hN : 1 ≤ N) :
    ∃ (R : ℝ) (A : Finset (Fin 4 → ℤ)), (N : ℝ) ≤ R ∧ R ≤ 4*N ∧
      R ≤ 52*A.card ∧ (∀ x ∈ A, OnSphere R x ∧ x 0 = 0) ∧
      HasEquation A (level ((R : ℂ)^2)) 1 := by
  obtain ⟨u, B, hl, hu, hb, he⟩ := many hN
  let R := Real.sqrt (u : ℝ)
  have hr : R^2 = (u : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hrl : (N : ℝ) ≤ R := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hr]
    exact_mod_cast hl
  have hru : R ≤ 4*N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hr]
    have hh : (u : ℝ) ≤ 12*(N : ℝ)^2 := by exact_mod_cast hu
    nlinarith [sq_nonneg (N : ℝ)]
  have hp : (R : ℂ) ≠ 0 := by
    have h : 0 < R := lt_of_lt_of_le (by exact_mod_cast hN) hrl
    exact_mod_cast h.ne'
  refine ⟨R, B.image embed, hrl, hru, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ injective]
    have hb' : (N : ℝ) ≤ 13*B.card := by exact_mod_cast hb
    linarith
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine ⟨?_, by simp [embed]⟩
    unfold OnSphere
    rw [hr, ← he x hx, Fin.sum_univ_succ]
    simp [embed, q]
  refine ⟨X 0, by simp, ⟨Fin.cons (R : ℂ) (fun _ : Fin 3 => 0), ?_, ?_⟩, ?_⟩
  · change (∑ i : Fin 4, (Fin.cons (R : ℂ) (fun _ : Fin 3 => 0) i)^2) = (R : ℂ)^2
    rw [Fin.sum_univ_succ]
    simp
  · simpa using hp
  intro y hy
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  simp [embed]

end BeyondBox.SphereBands
