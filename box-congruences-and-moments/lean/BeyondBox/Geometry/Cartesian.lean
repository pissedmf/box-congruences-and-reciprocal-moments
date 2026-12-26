module

public import BeyondBox.Geometry.Pivots

/-!
# The exact flat factor of a Cartesian grid

A maximizing coordinate flat frees the coordinates whose sets are larger
than p^t. The proof includes the cases t = 0, singleton inputs and ties.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Pivots

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  (A : ι → Finset (ZMod p)) (t : ℝ)

theorem slice_bound (T : AddSubgroup (ι → ZMod p)) (c : ι → ZMod p)
    (J : Finset ι) (hs : Separates T J) :
    (slice (box A) id T c).card ≤ ∏ i ∈ J, (A i).card := by
  rw [J.prod_subtype (p := fun i => i ∈ J) (fun i => Iff.rfl) (fun i => (A i).card)]
  let S := box fun i : J => A i
  rw [show (∏ i : J, (A i).card) = S.card from (card_box _).symm]
  apply card_le_card_of_injOn (fun x i => x (i : J))
  · exact fun _ hx => mem_box.mpr fun i => mem_box.mp (mem_slice.mp hx).1 _
  · intro x hx y hy he
    have hh : x - y ∈ T := by
      simpa using T.sub_mem (mem_slice.mp hx).2 (mem_slice.mp hy).2
    exact sub_eq_zero.mp (hs _ hh fun i hi => sub_eq_zero.mpr (congrFun he ⟨i,hi⟩))

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem normalization (J : Finset ι) :
    ((∏ i ∈ J, (A i).card : ℕ) : ℝ) / (((p ^ J.card : ℕ) : ℝ) ^ t) =
      ∏ i ∈ J, ((A i).card : ℝ) / (p : ℝ)^t := by
  rw [prod_div_distrib, prod_const, Nat.cast_prod, Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm, Real.rpow_mul_natCast
      (Nat.cast_nonneg _)]

theorem cartesian_upper :
    phi (box A) id t ≤ ∏ i, max 1 (((A i).card : ℝ) / (p : ℝ)^t) := by
  obtain ⟨T,c,e⟩ := phi_attained (box A) id t
  obtain ⟨J,hJ,hr⟩ := pivot T
  rw [e]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (slice_bound A T c J hJ))
    (Lattice.charge_pos _ _).le).trans ?_
  rw [Lattice.charge, hr, normalization]
  refine (prod_le_prod₀ (fun i _ => by positivity) (fun i _ => le_max_right 1 _)).trans ?_
  exact prod_le_prod_of_subset_of_one_le₀ (subset_univ J) (fun _ _ => by positivity)
    (fun _ _ _ => le_max_left _ _)

def axes (p : ℕ) (J : Finset ι) : AddSubgroup (ι → ZMod p) where
  carrier := {x | ∀ i ∉ J, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  neg_mem' := by
    intro x hx i hi
    rw [Pi.neg_apply, hx i hi, neg_zero]

def restricted (c : ι → ZMod p) (J : Finset ι) :=
  box (fun i => if i ∈ J then A i else {c i})

omit [Fact p.Prime] in
theorem restricted_card (c : ι → ZMod p) (J : Finset ι) :
    (restricted A c J).card = ∏ i ∈ J, (A i).card := by
  simp only [restricted, card_box, apply_ite Finset.card, card_singleton, ← prod_filter]
  simp

theorem axes_card (J : Finset ι) : Nat.card (axes p J) = p ^ J.card := by
  have he : (axes p J : Set (ι → ZMod p)) =
      ↑(restricted (fun _ => univ) 0 J : Finset (ι → ZMod p)) := by
    ext x
    change (∀ i ∉ J, x i = 0) ↔ _ ∈ restricted _ _ _
    rw [restricted, mem_box]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ J <;> simp [hi]
  change Nat.card (axes p J : Set (ι → ZMod p)) = _
  rw [he, Nat.card_coe_set_eq, Set.ncard_coe_finset, restricted_card]
  simp [ZMod.card]

theorem free_coordinates (hA : ∀ i, (A i).Nonempty) (J : Finset ι) :
    (∏ i ∈ J, ((A i).card : ℝ) / (p : ℝ)^t) ≤ phi (box A) id t := by
  choose c hc using hA
  have hsub : restricted A c J ⊆ slice (box A) id (axes p J) c := by
    intro x hx
    have hv := mem_box.mp hx
    have hh (i : ι) (hi : i ∉ J) : x i = c i := by simpa [hi] using hv i
    refine mem_slice.mpr ⟨mem_box.mpr ?_, fun i hi => sub_eq_zero.mpr (hh i hi)⟩
    intro i
    by_cases hi : i ∈ J
    · simpa [hi] using hv i
    · rw [hh i hi]
      exact hc i
  rw [← normalization, ← restricted_card A c J, ← axes_card]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
    (Lattice.charge_pos (axes p J) t).le).trans (slice_le _ _ _ _ _)

theorem cartesian (hA : ∀ i, (A i).Nonempty) :
    phi (box A) id t = ∏ i, max 1 (((A i).card : ℝ) / (p : ℝ)^t) := by
  apply le_antisymm (cartesian_upper A t)
  refine le_trans ?_ (free_coordinates A t hA
    (univ.filter fun i => 1 < ((A i).card : ℝ) / (p : ℝ)^t))
  rw [prod_filter]
  exact le_of_eq (prod_congr rfl fun i _ => by split <;> simp_all only [max_eq_right,
    max_eq_left, le_of_lt, not_lt])

/-- Proposition 2.7. The ambient coordinates can be mixed by an arbitrary
additive equivalence and then translated. -/
theorem affine {W : Type*} [AddCommGroup W] [Finite W] (e : (ι → ZMod p) ≃+ W)
    (b : W) (hA : ∀ i, (A i).Nonempty) :
    phi (box A) (fun x => e x + b) t =
      ∏ i, max 1 (((A i).card : ℝ) / (p : ℝ)^t) := by
  rw [phi_translate]
  exact (phi_equiv (box A) id t e).trans (cartesian A t hA)

end BeyondBox.Pivots
