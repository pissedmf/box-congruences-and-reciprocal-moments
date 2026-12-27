module

public import BeyondBox.TwistKummer.MordellWeil
public import BeyondBox.TwistKummer.Canonical
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# From a positive definite Mordell–Weil form to bounded integral codes
-/

@[expose] public section

noncomputable section

open Metric Real
open scoped Classical

namespace BeyondBox.TwistKummer


/-- A continuous homogeneous form suffices. No lower comparison
constant is part of the input. -/
structure HeightForm (r : ℕ) where
  form : (Fin r → ℝ) → ℝ
  cont : Continuous form
  square : ∀ a x, form ((a:ℝ) • x) = a^2 * form x
  positive : ∀ x, x ≠ 0 → 0 < form x

theorem HeightForm.lower {r : ℕ} (Q : HeightForm r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin r → ℝ, ∀ i, c * (x i)^2 ≤ Q.form x := by
  let S := sphere (0 : Fin r → ℝ) 1
  have aux : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c ≤ Q.form x := by
    by_cases hs : S.Nonempty
    · obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : Fin r → ℝ) 1).exists_isMinOn
        hs Q.cont.continuousOn
      exact ⟨Q.form u, Q.positive u (ne_of_mem_sphere hu one_ne_zero),
        fun _ hx ↦ hm hx⟩
    exact ⟨1, one_pos, fun x hx ↦ (hs ⟨x,hx⟩).elim⟩
  obtain ⟨c,hc,h⟩ := aux
  refine ⟨c,hc,?_⟩
  intro x i
  by_cases hx : x = 0
  · have hq : Q.form 0 = 0 := by simpa using Q.square 0 0
    simp [hx,hq]
  have hn := norm_pos_iff.mpr hx
  have hs : ‖x‖⁻¹ • x ∈ S := by
    rw [show S = sphere (0 : Fin r → ℝ) 1 from rfl, mem_sphere, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hu := h _ hs
  rw [Q.square, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hn 2)] at hu
  have hi := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at hi
  refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans hu
  exact (sq_abs (x i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hi 2)

variable {A B d : ℤ}

/-- Torsion label and free integral coordinates on one fixed twist.
The form is twice the canonical height on the free part. -/
structure FixedLattice (A B d : ℤ) where
  rank : ℕ
  torsion : ℕ
  tag : ℚ → ℚ → Fin torsion
  coord : ℚ → ℚ → Fin rank → ℤ
  injective : ∀ x y x' y' : ℚ, y ≠ 0 → y' ≠ 0 →
    (d:ℚ)*y^2 = cubic A B x → (d:ℚ)*y'^2 = cubic A B x' →
    tag x y = tag x' y' → coord x y = coord x' y' → x = x' ∧ y = y'
  form : HeightForm rank
  pairing : ∀ x y : ℚ, y ≠ 0 → (d:ℚ)*y^2 = cubic A B x →
    form.form (fun i ↦ coord x y i) = 2 * Duplication.canonical A B d x y

namespace FixedLattice

variable (L : FixedLattice A B d)

abbrev Labels := Fin L.torsion × (Fin L.rank → Bool)

def label (x y : ℚ) := Fintype.equivFin L.Labels
  (L.tag x y, fun i ↦ decide (0 ≤ L.coord x y i))

def index (x y : ℚ) (i : Fin L.rank) := (L.coord x y i).natAbs

theorem determine {x y x' y' : ℚ} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (he : (d:ℚ)*y^2 = cubic A B x) (he' : (d:ℚ)*y'^2 = cubic A B x')
    (ht : L.label x y = L.label x' y') (hi : L.index x y = L.index x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨ht₁,ht₂⟩ := Prod.mk.inj ((Fintype.equivFin L.Labels).injective ht)
  apply L.injective x y x' y' hy hy' he he' ht₁
  funext i
  have ha := congrFun hi i
  unfold index at ha
  have hs : 0 ≤ L.coord x y i ↔ 0 ≤ L.coord x' y' i := by simpa using congrFun ht₂ i
  omega

include L in
theorem data (hd : Squarefree d) (h : 4*A^3 + 27*B^2 ≠ 0) :
    Nonempty (MordellWeil (cubic A B) d) := by
  obtain ⟨c,hc,hf⟩ := L.form.lower
  obtain ⟨D,hD,hh⟩ := Duplication.bounds h
  refine ⟨⟨L.rank, Fintype.card L.Labels, L.label, L.index,
    fun _ _ _ _ hy hy' he he' ↦ L.determine hy hy' he he', c, D, hc, hD, ?_⟩⟩
  intro x y hy he i
  have hq := hf (fun j ↦ (L.coord x y j : ℝ)) i
  rw [L.pairing x y hy he] at hq
  have hi : (L.index x y i : ℝ) = |(L.coord x y i : ℝ)| := by
    rw [index, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hi, sq_abs]
  linarith only [hq, (abs_le.mp (hh d hd x y hy he).1).2]

end FixedLattice

end BeyondBox.TwistKummer
