module

public import BeyondBox.Cut.Counting
public import BeyondBox.Geometry.Converse

/-!
# Uniform translates and doubled boxes

We always cover by translates of one and the same smaller box. The terminal
estimate may therefore use a single set of widths. Overhangs at the boundary
are harmless, and no injectivity of the measurement is needed.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox

variable {D : Type*} [AddCommGroup D]

/-- The offsets in C cover A by copies of B. -/
def Covers (A B C : Finset D) : Prop :=
  ∀ x ∈ A, ∃ c ∈ C, x - c ∈ B

theorem Covers.chain {A B C F G : Finset D} (h : Covers A B C) (g : Covers B F G) :
    ∃ U, Covers A F U ∧ U.card ≤ C.card * G.card := by
  refine ⟨(C ×ˢ G).image (fun z => z.1 + z.2), ?_,
    card_image_le.trans (card_product _ _).le⟩
  intro x hx
  obtain ⟨c,hc,hx⟩ := h x hx
  obtain ⟨d,hd,hxd⟩ := g _ hx
  exact ⟨c+d, mem_image.mpr ⟨(c,d), mem_product.mpr ⟨hc,hd⟩, rfl⟩, by
    rwa [← sub_sub]⟩

theorem Covers.bound {A B C : Finset D} (h : Covers A B C) (E : Finset D)
    (he : E ⊆ A) {M : ℝ} (hm : ∀ c ∈ C, ∀ F ⊆ B, (∀ y ∈ F, y+c ∈ E) →
      (F.card : ℝ) ≤ M) : (E.card : ℝ) ≤ C.card * M := by
  let F c := B.filter (fun y => y+c ∈ E)
  let Z c := (F c).image (fun y => y+c)
  have hsub : E ⊆ C.biUnion Z := by
    intro x hx
    obtain ⟨c,hc,hx'⟩ := h x (he hx)
    exact mem_biUnion.mpr ⟨c,hc,mem_image.mpr
      ⟨x-c,mem_filter.mpr ⟨hx', by simpa using hx⟩, sub_add_cancel x c⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro c hc
  exact (Nat.cast_le.mpr card_image_le).trans (hm c hc (F c) (filter_subset _ _)
    (fun _ hy => (mem_filter.mp hy).2))

theorem Covers.flat {A B C : Finset D} (h : Covers A B C)
    {W : Type*} [AddCommGroup W] [Finite W] (a : D →+ W)
    (T : AddSubgroup W) (b : W) (t : ℝ) :
    ((slice A a T b).card : ℝ) ≤ C.card * (phi B a t * Lattice.charge T t) := by
  refine h.bound _ (filter_subset _ _) ?_
  intro c _ F hf hy
  have hsub : F ⊆ slice B a T (b - a c) := by
    intro y h
    refine mem_slice.mpr ⟨hf h, ?_⟩
    rw [sub_sub_eq_add_sub, ← map_add]
    exact (mem_slice.mp (hy _ h)).2
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((div_le_iff₀ (Lattice.charge_pos T t)).mp (slice_le _ _ _ _ _))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Widths ι)

def Widths.double : Widths ι where
  side i := 2 * h.side i
  pos i := Nat.mul_pos (by decide) (h.pos i)

theorem Widths.mem_double {x : ι → ℤ} :
    x ∈ h.double.grid ↔ ∀ i, 0 ≤ x i ∧ x i < 2 * (h.side i : ℤ) := by
  simp only [Widths.mem_grid, Widths.double, Nat.cast_mul, Nat.cast_ofNat]

theorem Widths.cover_double :
    ∃ C, Covers h.double.grid h.grid C ∧ C.card ≤ 2 ^ Fintype.card ι := by
  let d (b : ι → Bool) (i : ι) : ℤ := if b i then h.side i else 0
  refine ⟨univ.image d, ?_, card_image_le.trans (by simp)⟩
  intro x hx
  let b (i) := decide ((h.side i : ℤ) ≤ x i)
  refine ⟨d b, mem_image_of_mem _ (mem_univ _), (h.mem_grid _).mpr ?_⟩
  intro i
  have hi := h.mem_double.mp hx i
  simp only [Pi.sub_apply, d, b, decide_eq_true_eq]
  split <;> omega

theorem Widths.sum_in_double {x y : ι → ℤ} (hx : x ∈ h.grid) (hy : y ∈ h.grid) :
    x + y ∈ h.double.grid := by
  refine h.mem_double.mpr fun i => ?_
  have := (h.mem_grid _).mp hx i
  have := (h.mem_grid _).mp hy i
  rw [Pi.add_apply]
  omega

namespace Cut

def overhead (n : ℕ) := (2 : ℝ)^n

theorem one_le_overhead (n : ℕ) : 1 ≤ overhead n := one_le_pow₀ (by norm_num)

variable {W : Type*} [AddCommGroup W] [Finite W] (a : (ι → ℤ) →+ W)

theorem double_bound (T : AddSubgroup W) (b : W) (t : ℝ) :
    ((slice h.double.grid a T b).card : ℝ) ≤
      overhead (Fintype.card ι) * (phi h.grid a t * Lattice.charge T t) := by
  obtain ⟨C,hC,hc⟩ := h.cover_double
  refine (hC.flat a T b t).trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (phi_nonneg _ _ _) (Lattice.charge_pos _ _).le))
  unfold overhead
  exact_mod_cast hc

end Cut

end BeyondBox
