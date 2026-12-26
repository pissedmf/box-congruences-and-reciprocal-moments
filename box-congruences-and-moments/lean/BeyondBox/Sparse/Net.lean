module

public import BeyondBox.Sparse.Blocks

/-!
# A finite rational net of strict weight vectors

Round each coordinate down in steps of 1/N, scale by 1-1/N and add a
positive uniform offset. The grid of choices does not involve the prime.
-/

@[expose] public section

noncomputable section

open Finset

namespace BeyondBox.Sparse

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {θ : ι → ℝ}
  {D N : ℕ}

def net (D N : ℕ) (v : ι → Fin (N+1)) (i : ι) : ℝ :=
  (1 - 1/(N : ℝ)) * ((v i).val / (N : ℝ)) + 1 / (2 * D * (N : ℝ))

omit [Fintype ι] in
theorem net_positive (hd : 0 < D) (hn : 1 < N) (v : ι → Fin (N+1)) (i : ι) :
    0 < net D N v i := by
  have hn' : 1 < (N : ℝ) := by exact_mod_cast hn
  have he : 0 ≤ 1 - 1/(N : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn'.le)
  unfold net
  positivity

theorem round_down {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hn : 1 < N) :
    ∃ v : Fin (N+1), (v.val : ℝ) / N ≤ x ∧ x ≤ (v.val : ℝ)/N + 1/N := by
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have h := Nat.floor_le (by positivity : 0 ≤ x * N)
  have hv : ⌊x * (N : ℝ)⌋₊ ≤ N :=
    Nat.cast_le (α := ℝ) |>.mp (h.trans (mul_le_of_le_one_left (by positivity) h1))
  exact ⟨⟨_,Nat.lt_succ_iff.mpr hv⟩, (div_le_iff₀ (by positivity)).mpr h, by
    rw [← add_div, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le⟩

theorem exists_net (hd : 0 < D) (hn : 1 < N)
    (hD : ∀ e ∈ Λ, ∑ i, e i ≤ D) (ha : Admissible Λ θ)
    (hu : ∀ i, θ i ≤ 1) :
    ∃ v : ι → Fin (N+1),
      (∀ i, θ i ≤ net D N v i + 2/(N : ℝ)) ∧
      ∀ e ∈ Λ, ∑ i, e i * net D N v i ≤ 1 - 1/(2*(N : ℝ)) := by
  choose v hv hv' using fun i => round_down (ha.1 i) (hu i) hn
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hN' := zero_lt_one.trans hN
  have hd' : 0 < (D : ℝ) := Nat.cast_pos.mpr hd
  have hq : 0 ≤ 1 - 1/(N : ℝ) :=
    sub_nonneg.mpr ((div_le_one hN').mpr hN.le)
  refine ⟨v, fun i => ?_, fun e he => ?_⟩
  · have hsmall := mul_le_of_le_one_right (by positivity : 0 ≤ 1/(N : ℝ))
      ((hv i).trans (hu i))
    refine (hv' i).trans ?_
    unfold net
    have := (by positivity : (0 : ℝ) ≤ 1 / (2 * D * (N : ℝ)))
    rw [show (2 : ℝ) / N = 1 / N + 1 / N by ring]
    nlinarith
  · have hm : (∑ i, (e i : ℝ) * ((v i).val / (N : ℝ))) ≤ 1 :=
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i)
        (Nat.cast_nonneg (e i))).trans (ha.2 e he)
    have hm' : (∑ i, (e i : ℝ)) ≤ D := by exact_mod_cast hD e he
    calc
      _ = (1-1/(N : ℝ)) * (∑ i, (e i : ℝ) * ((v i).val / (N : ℝ))) +
          (∑ i, (e i : ℝ)) * (1 / (2 * D * (N : ℝ))) := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun i _ => by unfold net; ring
      _ ≤ (1-1/(N : ℝ)) * 1 + D * (1 / (2 * D * (N : ℝ))) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hm hq)
              (mul_le_mul_of_nonneg_right hm' (by positivity))
      _ = _ := by field_simp; ring

theorem unit_cap [DecidableEq ι] (hu : ∀ i, Pi.single i 1 ∈ Λ)
    (ha : Admissible Λ θ) (i : ι) : θ i ≤ 1 := by
  have h := ha.2 _ (hu i)
  rw [sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

end BeyondBox.Sparse
