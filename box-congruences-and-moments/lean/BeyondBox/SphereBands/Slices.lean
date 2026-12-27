module

public import BeyondBox.SphereBands.Cover
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Slicing a spherical band along one coordinate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d : ℕ} {R H ε a : ℝ}

/-- The lower dimensional estimate remains usable for a spherical slice
of any radius between zero and the ambient radius. -/
theorem OneBand.extended (h : OneBand d) (hd : 3 ≤ d) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R ρ H a : ℝ) (v : Fin d → ℝ) (A : Finset (Fin d → ℤ)),
      2 ≤ R → 0 ≤ ρ → ρ ≤ R → 0 ≤ H → (∑ i, v i^2) = 1 →
      (∀ x ∈ A, OnSphere ρ x ∧ |(∑ i, v i * (x i : ℝ)) - a| ≤ H) →
      (A.card : ℝ) ≤ C * (1+H) * R^((d:ℝ)-3+ε) := by
  obtain ⟨C, hC, hc⟩ := h ε hε
  let K := C + (cube d 2).card
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, ?_⟩
  intro R ρ H a v A hR hρ hr hH hv hA
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have he : 0 ≤ (d : ℝ)-3+ε := by
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  by_cases hρ' : 2 ≤ ρ
  · have hk' : C ≤ K := le_add_of_nonneg_right (by positivity)
    apply (hc ρ H a v A hρ' hH hv hA).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk' (by positivity))
      (Real.rpow_le_rpow hρ hr he) (by positivity) (by positivity)
  apply (small_radius hρ (le_of_not_ge hρ') (A := A) (fun x hx => (hA x hx).1)).trans
  refine le_trans (show ((cube d 2).card : ℝ) ≤ K by unfold K; linarith) ?_
  exact (le_mul_of_one_le_right hk.le (show 1 ≤ 1+H by linarith)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 he))

/-- Select one coordinate to freeze while retaining at least half the length
of the normal. -/
theorem retain_normal {v : Fin (d+1) → ℝ} (hd : 3 ≤ d) (hv : (∑ i, v i^2) = 1) :
    ∃ (p : Fin (d+1)) (s : ℝ),
      1/2 ≤ s ∧ (∑ i : Fin d, (v (p.succAbove i) / s)^2) = 1 := by
  have h : ∃ p, v p ^ 2 ≤ 1/2 := by
    by_contra! hn
    have hh := sum_le_sum (s := univ) fun i _ => (hn i).le
    rw [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    push_cast at hh
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨p, hp⟩ := h
  let s := Real.sqrt (1 - v p^2)
  have hs : s^2 = 1-v p^2 := Real.sq_sqrt (by linarith)
  have hs' : 1/2 ≤ s := le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
  refine ⟨p, s, hs', ?_⟩
  simp only [div_pow, ← sum_div]
  rw [Fin.sum_univ_succAbove _ p] at hv
  exact (div_eq_one_iff_eq (by linarith : s^2 ≠ 0)).mpr (by linarith)

def omitSite (p : Fin (d+1)) (x : Fin (d+1) → ℤ) := fun i => x (p.succAbove i)

theorem omit_injective (p : Fin (d+1)) (z : ℤ)
    {A : Finset (Fin (d+1) → ℤ)} (h : ∀ x ∈ A, x p = z) :
    Set.InjOn (omitSite p) ↑A := by
  intro x hx y hy he
  funext i
  by_cases hi : i = p
  · subst i
    exact (h x hx).trans (h y hy).symm
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
  exact congrFun he l

theorem slice_member {p : Fin (d+1)} {x : Fin (d+1) → ℤ} {z : ℤ}
    {v : Fin (d+1) → ℝ} {s : ℝ} (hs : 1/2 ≤ s) (hH : 0 ≤ H) (hz : x p = z)
    (hx : (∑ i, (x i : ℝ)^2) = R^2 ∧ |(∑ i, v i * (x i : ℝ))-a| ≤ H) :
    OnSphere (Real.sqrt (R^2 - (z : ℝ)^2)) (omitSite p x) ∧
      |(∑ i, v (p.succAbove i) / s * (omitSite p x i : ℝ)) -
        (a - v p * (z : ℝ))/s| ≤ 2*H := by
  obtain ⟨hx, hv⟩ := hx
  rw [Fin.sum_univ_succAbove _ p, hz] at hx hv
  constructor
  · have he : 0 ≤ R^2 - (z : ℝ)^2 := by
      have hh : 0 ≤ ∑ i, (x (p.succAbove i) : ℝ)^2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith
    unfold OnSphere omitSite
    rw [Real.sq_sqrt he]
    linarith
  have hs' : 0 < s := by linarith
  unfold omitSite
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [div_sub_div_same, abs_div, abs_of_pos hs', div_le_iff₀ hs']
  have hh := abs_le.mp hv
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 500000 in
/-- Summing the estimates of the slices, including radius zero. -/
theorem OneBand.succ (hd : 3 ≤ d) (h : OneBand d) : OneBand (d+1) := by
  intro ε hε
  obtain ⟨C, hC, hc⟩ := h.extended hd hε
  refine ⟨6*C, by positivity, ?_⟩
  intro R H a v A hR hH hv hA
  have hr : 0 < R := by linarith
  obtain ⟨p, s, hs, hu⟩ := retain_normal hd hv
  let B := fun z : ℤ => A.filter fun x => x p = z
  have hB : A ⊆ (integers R).biUnion B := by
    intro x hx
    exact mem_biUnion.mpr ⟨x p, mem_integers (coord_bound (hA x hx).1 hr.le p),
      mem_filter.mpr ⟨hx, rfl⟩⟩
  have hb (z : ℤ) (_ : z ∈ integers R) :
      ((B z).card : ℝ) ≤ C * (1+2*H) * R^((d:ℝ)-3+ε) := by
    have he := omit_injective p z (A := B z) (fun x hx => (mem_filter.mp hx).2)
    rw [← card_image_of_injOn he]
    apply hc R (Real.sqrt (R^2-(z:ℝ)^2)) (2*H) ((a-v p * (z:ℝ))/s)
      (fun i => v (p.succAbove i) / s) _ hR (Real.sqrt_nonneg _) _ (by positivity) hu
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hx, hz⟩ := mem_filter.mp hx
      exact slice_member hs hH hz (hA x hx)
    exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg (z:ℝ)))).trans_eq (Real.sqrt_sq hr.le)
  apply (cover_estimate hB hb).trans
  have hi := integers_card (show 1 ≤ R by linarith)
  rw [Nat.cast_add, Nat.cast_one, show (d:ℝ)+1-3+ε = (d:ℝ)-3+ε+1 by ring,
    Real.rpow_add hr ((d:ℝ)-3+ε) 1, Real.rpow_one]
  apply (mul_le_mul_of_nonneg_right hi (by positivity)).trans
  have hh : 1+2*H ≤ 2*(1+H) := by linarith
  calc
    _ ≤ 3*R*(C*(2*(1+H))*R^((d:ℝ)-3+ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh hC.le) (by positivity)) (by positivity)
    _ = _ := by ring

theorem OneBand.lift (h : OneBand 3) (hd : 3 ≤ d) : OneBand d := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ d hd ih => exact OneBand.succ hd ih

end BeyondBox.SphereBands
