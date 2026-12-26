module

public import BeyondBox.Geometry.Packing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import BoxMoments.Analysis.Mixed

/-!
# An integer box and its saturated sections

The map scales before taking the real subspace. Intersecting with its
*entire* image ensures saturation, even when the short vectors giving the
subspace happen to be dependent modulo the counting prime.
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory Metric BoxMoments

namespace BeyondBox

structure Widths (ι : Type*) where
  side : ι → ℕ
  pos : ∀ i, 0 < side i

abbrev Space (ι : Type*) := EuclideanSpace ℝ ι

namespace Widths

variable {ι : Type*} [Fintype ι] (h : Widths ι)

def scale : (ι → ℤ) →+ Space ι where
  toFun x := WithLp.toLp 2 fun i => (x i : ℝ) / h.side i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_div]

omit [Fintype ι] in
theorem scale_apply (x : ι → ℤ) (i : ι) :
    (h.scale x) i = (x i : ℝ) / h.side i := rfl

omit [Fintype ι] in
theorem positive (i : ι) : 0 < (h.side i : ℝ) := by exact_mod_cast h.pos i

omit [Fintype ι] in
theorem scale_injective : Function.Injective h.scale := by
  intro x y e
  funext i
  have hxy := congrArg (fun v : Space ι => v i) e
  simp only [scale_apply, div_left_inj₀ (h.positive i).ne'] at hxy
  exact_mod_cast hxy

theorem digit_le (x : ι → ℤ) (i : ι) :
    |(x i : ℝ)| ≤ ‖h.scale x‖ * h.side i := by
  have h₁ := PiLp.norm_apply_le (h.scale x) i
  rw [h.scale_apply, Real.norm_eq_abs, abs_div, abs_of_pos (h.positive i)] at h₁
  exact (div_le_iff₀ (h.positive i)).mp h₁

variable (U : Submodule ℝ (Space ι))

def lattice : Submodule ℤ U :=
  AddSubgroup.toIntSubmodule (h.scale.range.comap U.subtype.toAddMonoidHom)

omit [Fintype ι] in
theorem mem_lattice (u : U) :
    u ∈ h.lattice U ↔ ∃ x, h.scale x = (u : Space ι) := Iff.rfl

def digits : h.lattice U →+ (ι → ℤ) where
  toFun v := ((h.mem_lattice U v).mp v.property).choose
  map_zero' := by
    apply h.scale_injective
    rw [map_zero]
    exact ((h.mem_lattice U 0).mp (zero_mem _)).choose_spec
  map_add' v w := by
    apply h.scale_injective
    rw [map_add, ((h.mem_lattice U _).mp (v+w).property).choose_spec,
      ((h.mem_lattice U _).mp v.property).choose_spec,
      ((h.mem_lattice U _).mp w.property).choose_spec]
    rfl

omit [Fintype ι] in
@[simp] theorem scale_digits (v : h.lattice U) :
    h.scale (h.digits U v) = ((v : U) : Space ι) :=
  ((h.mem_lattice U _).mp v.property).choose_spec

omit [Fintype ι] in
theorem digits_injective : Function.Injective (h.digits U) := by
  intro v w hvw
  have he := congrArg h.scale hvw
  rw [scale_digits, scale_digits] at he
  exact Subtype.ext (Subtype.ext he)

theorem norm_digits (v : h.lattice U) : ‖h.scale (h.digits U v)‖ = ‖v‖ := by
  rw [scale_digits]
  rfl

instance discrete : DiscreteTopology (h.lattice U) := by
  classical
  let N := univ.sup h.side + 1
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨1 / N, by positivity, fun v hv => ?_⟩
  rw [dist_zero_right, lt_div_iff₀ hn] at hv
  apply h.digits_injective
  rw [map_zero]
  funext i
  have hi : h.side i ≤ N := (le_sup (mem_univ i)).trans (Nat.le_succ _)
  have hx := h.digit_le (h.digits U v) i
  rw [norm_digits] at hx
  have hz := (hx.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (norm_nonneg _))).trans_lt hv
  have : |h.digits U v i| < (1 : ℤ) := by exact_mod_cast hz
  rw [abs_lt] at this
  change h.digits U v i = 0
  omega

variable [DecidableEq ι]

def grid := box (fun i => Ico (0 : ℤ) (h.side i))

theorem mem_grid (x : ι → ℤ) :
    x ∈ h.grid ↔ ∀ i, 0 ≤ x i ∧ x i < h.side i := by
  simp only [grid, mem_box, mem_Ico]

theorem norm_sub_le {x y : ι → ℤ} (hx : x ∈ h.grid) (hy : y ∈ h.grid) :
    ‖h.scale (x - y)‖ ≤ Real.sqrt (Fintype.card ι) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : ι, (1 : ℝ)^2 := by
      apply sum_le_sum
      intro i _
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [scale_apply, Real.norm_eq_abs, abs_div, abs_of_pos (h.positive i),
        div_le_one (h.positive i), Pi.sub_apply]
      have hx' := (h.mem_grid x).mp hx i
      have hy' := (h.mem_grid y).mp hy i
      exact_mod_cast (show |x i - y i| ≤ (h.side i : ℤ) by rw [abs_le]; omega)
    _ = _ := by simp

end Widths

end BeyondBox
