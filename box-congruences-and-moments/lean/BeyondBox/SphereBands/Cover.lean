module

public import BeyondBox.SphereBands.Narrow
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

/-!
# Uniform subdivisions and bounded-radius counts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M : ℕ} {m : Measurement d M} {S : Set (Normals k M)}
  {R r δ H : ℝ} {A : Finset (Fin d → ℤ)}

theorem coord_bound {x : Fin d → ℤ} (hx : OnSphere R x) (hR : 0 ≤ R) (i : Fin d) :
    |(x i : ℝ)| ≤ R := by
  have h := (single_le_sum (f := fun j => (x j : ℝ)^2) (fun j _ => sq_nonneg _)
    (mem_univ i)).trans_eq hx
  exact le_of_sq_le_sq (by rwa [sq_abs]) hR

def integers (r : ℝ) : Finset ℤ := Icc (-⌊r⌋) ⌊r⌋

theorem mem_integers {z : ℤ} (h : |(z : ℝ)| ≤ r) : z ∈ integers r := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact mem_Icc.mpr ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)), Int.le_floor.mpr hu⟩

theorem integers_card (hr : 1 ≤ r) : ((integers r).card : ℝ) ≤ 3*r := by
  have hf := Int.floor_nonneg.mpr (by linarith : 0 ≤ r)
  rw [integers, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le r]

def cube (d : ℕ) (r : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => integers r

theorem small_radius (hR : 0 ≤ R) (hr : R ≤ r) (h : ∀ x ∈ A, OnSphere R x) :
    (A.card : ℝ) ≤ (cube d r).card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact Fintype.mem_piFinset.mpr fun i => mem_integers ((coord_bound (h x hx) hR i).trans hr)

/-- A uniform simultaneous subdivision, including both endpoints. -/
theorem subdivision (hR : 0 < R) (hH : 0 ≤ H) (δ : ℝ) (a : Fin k → ℝ) :
    ∃ (n : ℕ) (c : (Fin k → Fin n) → Fin k → ℝ),
      (n : ℝ) ≤ 2*H*R^δ + 1 ∧
      ∀ y : Fin k → ℝ, (∀ j, |y j - a j| ≤ H) →
        ∃ b, ∀ j, |y j - c b j| ≤ R^(-δ) := by
  let n := ⌊2*H*R^δ⌋₊ + 1
  let c := fun (b : Fin k → Fin n) (j : Fin k) => a j - H + (b j).val / (R^δ)
  refine ⟨n, c, ?_, ?_⟩
  · unfold n
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*H*R^δ by positivity)]
  intro y hy
  have hp : 0 < R^δ := by positivity
  let p := fun j => (y j - a j + H) * R^δ
  have hl (j) : 0 ≤ p j :=
    mul_nonneg (by linarith [(abs_le.mp (hy j)).1]) hp.le
  have hu (j) : p j ≤ 2*H*R^δ :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hy j)).2]) hp.le
  let b := fun j => (⟨⌊p j⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hu j))⟩ : Fin n)
  refine ⟨b, fun j => ?_⟩
  have hf : (⌊p j⌋₊ : ℝ) / R^δ ≤ y j - a j + H := (div_le_iff₀ hp).mpr (Nat.floor_le (hl j))
  have hg : y j - a j + H < ((⌊p j⌋₊ : ℝ)+1) / R^δ :=
    (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)
  rw [add_div, one_div] at hg
  rw [Real.rpow_neg hR.le]
  change |y j - (a j - H + (⌊p j⌋₊ : ℝ) / R^δ)| ≤ _
  exact abs_le.mpr ⟨by linarith [inv_pos.mpr hp], by linarith⟩

/-- In particular in dimension four with two measurements the cover has
at most (2 H R^δ + 1)^2 pieces. It does not bound points on each surface. -/
theorem NarrowSupport.cover (hs : NarrowSupport m S) (hd : 0 < δ) (hδ : δ < 1) :
    ∃ (D : ℕ) (r : ℝ), 1 ≤ r ∧
    ∀ R : ℝ, r ≤ R → ∀ H : ℝ, 0 ≤ H → ∀ v ∈ S, ∀ (a : Fin k → ℝ)
      (A : Finset (Fin d → ℤ)),
      (∀ x ∈ A, OnSphere R x ∧ ∀ j, |Measured m R (v j) x - a j| ≤ H) →
      ∃ (n : ℕ) (P : (Fin k → Fin n) → Finset (Fin d → ℤ)),
        (n : ℝ) ≤ 2*H*R^δ + 1 ∧ A ⊆ univ.biUnion P ∧
        ∀ b, P b ⊆ A ∧ HasEquation (P b) (level ((R : ℂ)^2)) D ∧
          ∃ c, Narrow m R δ v c (P b) := by
  obtain ⟨D, r, hr, h⟩ := hs δ hd hδ
  refine ⟨D, r, hr, ?_⟩
  intro R hR H hH v hv a A hA
  obtain ⟨n, c, hn, hc⟩ := subdivision (show 0 < R by linarith) hH δ a
  let P := fun b => A.filter fun x => ∀ j, |Measured m R (v j) x - c b j| ≤ R^(-δ)
  refine ⟨n, P, hn, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb⟩ := hc (fun j => Measured m R (v j) x) (hA x hx).2
    exact mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨hx, hb⟩⟩
  intro b
  have hP : Narrow m R δ v (c b) (P b) :=
    fun x hx => ⟨(hA x (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  exact ⟨filter_subset .., h R hR v hv _ _ hP, c b, hP⟩

theorem cover_estimate {ι α : Type*} [DecidableEq α] {I : Finset ι} {P : ι → Finset α} {A : Finset α}
    {C : ℝ} (h : A ⊆ I.biUnion P) (hb : ∀ i ∈ I, ((P i).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ I.card * C := by
  apply (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  exact (sum_le_sum hb).trans_eq (by simp)

end BeyondBox.SphereBands
