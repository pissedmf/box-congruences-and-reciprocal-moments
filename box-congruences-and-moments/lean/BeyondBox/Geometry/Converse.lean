module

public import BeyondBox.Geometry.Determinant

/-!
# From a rich flat back to a determinant

For a maximizing flat choose one preimage. Differences of all preimages
span the real section, whereas the determinant measures its full integer
lattice. The finite-index comparison bridges these two different objects.
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory Metric
open scoped Classical

namespace BeyondBox.Widths

variable {ι W : Type*} [Fintype ι] (h : Widths ι)

theorem differences (A : Finset (ι → ℤ)) (z : ι → ℤ) :
    ∃ (U : Submodule ℝ (Space ι)) (X : Finset (h.lattice U)),
      Submodule.span ℝ ((fun v : h.lattice U => (v : U)) '' (X : Set (h.lattice U))) = ⊤ ∧
      X.card = A.card ∧ (∀ v ∈ X, ∃ y ∈ A, h.digits U v = y - z) := by
  let d (y : A) := h.scale (y.val - z)
  let U := Submodule.span ℝ (Set.range d)
  let v (y : A) : h.lattice U :=
    ⟨⟨d y, Submodule.subset_span (Set.mem_range_self y)⟩,
      (h.mem_lattice U _).mpr ⟨y.val - z, rfl⟩⟩
  have hv (y : A) : h.digits U (v y) = y.val - z := by
    apply h.scale_injective
    rw [scale_digits]
  have inj : Function.Injective v := by
    intro y y' e
    apply Subtype.ext
    exact sub_left_inj.mp ((hv y).symm.trans ((congrArg _ e).trans (hv y')))
  refine ⟨U, univ.image v, ?_, ?_, ?_⟩
  · apply Submodule.map_injective_of_injective U.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      coe_image, coe_univ, Set.image_image, Set.image_image, Set.image_univ]
    rfl
  · rw [card_image_of_injective _ inj, univ_eq_attach, card_attach]
  · intro w hw
    obtain ⟨y, _, rfl⟩ := mem_image.mp hw
    exact ⟨_, y.property, hv y⟩

theorem full_lattice {U : Submodule ℝ (Space ι)} {X : Finset (h.lattice U)}
    (hX : Submodule.span ℝ ((fun v : h.lattice U => (v : U)) '' (X : Set (h.lattice U))) = ⊤) :
    IsZLattice ℝ (h.lattice U) := by
  constructor
  apply top_unique
  rw [← hX]
  apply Submodule.span_mono
  rintro _ ⟨x, _, rfl⟩
  exact x.property

variable [DecidableEq ι] [AddCommGroup W] [Finite W] (a : (ι → ℤ) →+ W)

theorem grid_nonempty : h.grid.Nonempty :=
  ⟨0, (h.mem_grid 0).mpr fun i => ⟨le_rfl, by simpa using h.pos i⟩⟩

/-- Lemma 2.2. There is one section realizing the converse bound. Its
constant depends only on the ambient dimension and the section dimension. -/
theorem phi_le (b : W) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ U : Submodule ℝ (Space ι), IsZLattice ℝ (h.lattice U) ∧
      phi h.grid (fun y => a y + b) t ≤
        Lattice.largeVolume (Fintype.card ι) (finrank ℝ U) * h.score U a t := by
  rw [phi_translate]
  obtain ⟨T, c, hmax⟩ := phi_attained h.grid a t
  have hn : (slice h.grid a T c).Nonempty := by
    by_contra! he
    have hl := one_le_phi h.grid_nonempty a t
    rw [hmax, he, card_empty, Nat.cast_zero, zero_div] at hl
    exact one_pos.not_ge hl
  obtain ⟨z, hz⟩ := hn
  obtain ⟨U, X, hX, hx, hd⟩ := h.differences (slice h.grid a T c) z
  have hL := h.full_lattice hX
  refine ⟨U, hL, ?_⟩
  have ha (v) (hv : v ∈ X) : (a.comp (h.digits U)) v ∈ T := by
    obtain ⟨y, hy, e⟩ := hd v hv
    rw [AddMonoidHom.comp_apply, e, map_sub]
    simpa only [sub_sub_sub_cancel_right] using
      T.sub_mem (mem_slice.mp hy).2 (mem_slice.mp hz).2
  have hr (v) (hv : v ∈ X) : ‖(v : U)‖ ≤ Real.sqrt (Fintype.card ι) := by
    obtain ⟨y, hy, e⟩ := hd v hv
    have hh := h.norm_sub_le (mem_slice.mp hy).1 (mem_slice.mp hz).1
    rw [← e, norm_digits] at hh
    exact hh
  have hpack := Lattice.packing volume (a.comp (h.digits U)) T X hX ha hr ht ht'
  rw [hx, ← Lattice.largeVolume_eq] at hpack
  have hd₀ := Lattice.charge_pos (h.direction U a) t
  have hc := ZLattice.covolume_pos (h.lattice U) volume
  rw [hmax, score, ← div_eq_mul_one_div, le_div_iff₀ (mul_pos hd₀ hc),
    ← mul_assoc, div_mul_eq_mul_div]
  exact hpack

end BeyondBox.Widths
