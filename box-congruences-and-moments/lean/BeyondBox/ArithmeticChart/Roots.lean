module

public import BeyondBox.ArithmeticChart.Eliminate
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Why at most the fibre degree many tests suffice
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {F A : Type*} [Field F] [CommRing A] {r k : ℕ}

/-- Each root of h occurs with multiplicity at most r. Raising the test
to the r-th power handles nonreduced fibres in every characteristic. -/
theorem dvd_power [IsAlgClosed F] {h q : F[X]} (hr : 0 < r) (hd : h.natDegree = r)
    (hv : ∀ z, h.eval z = 0 → q.eval z = 0) : h ∣ q^r := by
  have hn : h ≠ 0 := by rintro rfl; simp at hd; omega
  have ht (s : Multiset F) (hs : ∀ z ∈ s, q.eval z = 0) :
      (s.map (fun z => X - C z)).prod ∣ q^s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ']
      exact mul_dvd_mul (dvd_iff_isRoot.mpr (hs z (Multiset.mem_cons_self _ _)))
        (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
  have hc : C h.leadingCoeff ∣ (1:F[X]) :=
    ((isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)).map C).dvd
  have he := mul_dvd_mul hc (ht h.roots (fun z hz => hv z ((mem_roots hn).mp hz)))
  have hs := splits_iff_card_roots.mp (IsAlgClosed.splits h)
  rw [one_mul,C_leadingCoeff_mul_prod_multiset_X_sub_C hs,hs,hd] at he
  exact he

theorem exists_test_root [IsAlgClosed F] {h q : F[X]} (hr : 0 < r)
    (hd : h.natDegree = r) (hk : (q^r).natDegree ≤ k)
    (hne : reduceBy h (q^r) r k ≠ 0) :
    ∃ z, h.eval z = 0 ∧ q.eval z ≠ 0 := by
  by_contra! hfail
  have hh := reduce_dvd (dvd_power hr hd hfail) r k
  have hl := natDegree_le_of_dvd hh hne
  have hu := reduce_degree hr hd (q := q^r) (k := k) (by omega)
  omega

/-- A tuple with repetition. Empty places contribute the constant one. -/
abbrev Pack (r : ℕ) (T : Finset A) := Fin r → Option T

def pack {T : Finset A} (u : Pack r T) : A :=
  ∏ i, (u i).elim 1 Subtype.val

theorem pack_nonzero {T : Finset A} {e : A →+* F} (he : ∀ t ∈ T, e t ≠ 0)
    (u : Pack r T) : e (pack u) ≠ 0 := by
  rw [pack,map_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  cases u i with
  | none => simp
  | some a => exact he _ a.property

omit [CommRing A] in
theorem pack_card {M o d : ℕ} {T : Finset A} (hm : 2 ≤ M) (hc : T.card ≤ M^o) (hr : r ≤ d) :
    Fintype.card (Pack r T) ≤ M^((o+1)*d) := by
  have h : 1 ≤ M := by omega
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_coe,Fintype.card_fin,pow_mul]
  refine (Nat.pow_le_pow_left (show T.card+1 ≤ M^(o+1) from ?_) _).trans
    (pow_le_pow_right₀ (one_le_pow₀ h) hr)
  rw [pow_succ]
  exact (Nat.add_le_add hc (one_le_pow₀ h)).trans (by
    rw [← mul_two];exact Nat.mul_le_mul_left _ hm)

/-- If there is no common good root, assigning one failed test to each
distinct root defeats a tuple of length r. -/
theorem common_root [IsAlgClosed F] (T : Finset A) (e : F → A →+* F)
    {h : F[X]} (hr : 0 < r) (hd : h.natDegree = r)
    (ht : ∀ u : Pack r T, ∃ z, h.eval z = 0 ∧ e z (pack u) ≠ 0) :
    ∃ z, h.eval z = 0 ∧ ∀ t ∈ T, e z t ≠ 0 := by
  by_contra! hf
  have hn : h ≠ 0 := by rintro rfl; simp at hd; omega
  let R := h.roots.toFinset
  have hc : Fintype.card R ≤ r := by
    rw [Fintype.card_coe,← hd,← (splits_iff_card_roots.mp (IsAlgClosed.splits h))]
    exact Multiset.toFinset_card_le _
  have hp (z : R) : ∃ t : T, e z.val t = 0 := by
    obtain ⟨t,hT,hu⟩ := hf z.val ((mem_roots hn).mp (Multiset.mem_toFinset.mp z.property))
    exact ⟨⟨t,hT⟩,hu⟩
  choose t hT using hp
  let i : R ↪ Fin r := (Fintype.equivFin R).toEmbedding.trans (Fin.castLEEmb hc)
  let u : Pack r T := Function.extend i (fun z => some (t z)) (fun _ => none)
  obtain ⟨z,hz,hu⟩ := ht u
  let j : R := ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)⟩
  apply hu
  rw [pack,map_prod]
  apply prod_eq_zero (mem_univ (i j))
  rw [show u (i j) = some (t j) from i.injective.extend_apply _ _ _]
  exact hT j

end BeyondBox.ArithmeticChart
