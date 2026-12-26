module

public import BeyondBox.Geometry.Flats

/-!
# Coordinate projections on additive subgroups over prime fields

A minimal separating family of coordinates is also surjective. For each
coordinate, minimality gives a vector supported there within the family.
This proves the pivot lemma without selecting or inverting a matrix.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox

variable {α W V : Type*} [AddCommGroup W] [AddCommGroup V] [Finite W] [Finite V]

theorem phi_le_map (A : Finset α) (f : α → W) (t : ℝ) (e : W →+ V)
    (he : Function.Injective e) : phi A f t ≤ phi A (fun x => e (f x)) t := by
  obtain ⟨T,b,h⟩ := phi_attained A f t
  have hc : Lattice.charge T t = Lattice.charge (T.map e) t := by
    unfold Lattice.charge
    rw [Nat.card_congr (T.equivMapOfInjective e he).toEquiv]
  rw [h, hc]
  refine le_trans ?_ (slice_le _ _ _ (T.map e) (e b))
  apply div_le_div_of_nonneg_right _ (Lattice.charge_pos _ _).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_slice.mpr ⟨(mem_slice.mp hx).1, f x - b, (mem_slice.mp hx).2, map_sub e _ _⟩

theorem phi_equiv (A : Finset α) (f : α → W) (t : ℝ) (e : W ≃+ V) :
    phi A (fun x => e (f x)) t = phi A f t := by
  apply le_antisymm _ (phi_le_map A f t e.toAddMonoidHom e.injective)
  simpa using phi_le_map A (fun x => e (f x)) t e.symm.toAddMonoidHom e.symm.injective

namespace Pivots

variable {ι : Type*} {p : ℕ} [Fact p.Prime] (T : AddSubgroup (ι → ZMod p))

def Separates (J : Finset ι) : Prop :=
  ∀ v ∈ T, (∀ i ∈ J, v i = 0) → v = 0

theorem minimal [Fintype ι] [DecidableEq ι] :
    ∃ J : Finset ι, Separates T J ∧ ∀ i ∈ J, ∃ v ∈ T, v i ≠ 0 ∧
      ∀ j ∈ J, j ≠ i → v j = 0 := by
  let C := univ.filter (Separates T)
  have hC : C.Nonempty := ⟨univ, mem_filter.mpr
    ⟨mem_univ _, fun v _ h => funext fun i => h i (mem_univ i)⟩⟩
  obtain ⟨J,hJ,hmin⟩ := exists_min_image C card hC
  have hs := (mem_filter.mp hJ).2
  refine ⟨J, hs, fun i hi => ?_⟩
  have hfail : ¬ Separates T (J.erase i) := fun he =>
    (card_lt_card (erase_ssubset hi)).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _, he⟩))
  unfold Separates at hfail
  push Not at hfail
  obtain ⟨v,hv,hz,hne⟩ := hfail
  refine ⟨v, hv, ?_, fun j hj hji => hz j (mem_erase.mpr ⟨hji, hj⟩)⟩
  intro h
  apply hne (hs _ hv _)
  intro j hj
  by_cases he : j = i
  · rwa [he]
  exact hz j (mem_erase.mpr ⟨he,hj⟩)

theorem pivot [Fintype ι] [DecidableEq ι] :
    ∃ J : Finset ι, Separates T J ∧ Nat.card T = p ^ J.card := by
  obtain ⟨J,hJ,h⟩ := minimal T
  choose v hv hne hz using fun i : J => h i i.property
  let f (x : T) (i : J) := x.val i
  have hbij : Function.Bijective f := by
    constructor
    · intro x y e
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact hJ _ (T.sub_mem x.property y.property) fun i hi =>
        sub_eq_zero.mpr (congrFun e ⟨i,hi⟩)
    · intro y
      let c (i : J) := (y i / v i i).val
      have hg : (∑ i : J, c i • v i) ∈ T :=
        T.sum_mem fun i _ => T.nsmul_mem (hv i) _
      refine ⟨⟨_, hg⟩, ?_⟩
      funext j
      change (∑ i : J, c i • v i) j = _
      rw [← show (∑ i : J, (c i • v i) j) = (∑ i : J, c i • v i) j from
        (Finset.sum_apply _ _ _).symm, sum_eq_single j]
      · rw [Pi.smul_apply, nsmul_eq_mul]
        exact (congrArg (· * v j j) (ZMod.natCast_zmod_val (y j / v j j))).trans
          (div_mul_cancel₀ _ (hne j))
      · intro i _ hij
        rw [Pi.smul_apply, hz i j j.property (fun he => hij (Subtype.ext he.symm)), smul_zero]
      · simp
  refine ⟨J, hJ, (Nat.card_congr (Equiv.ofBijective f hbij)).trans ?_⟩
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]

end Pivots

end BeyondBox
