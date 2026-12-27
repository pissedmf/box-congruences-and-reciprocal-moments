module

public import BeyondBox.FibreFamily.Series

/-!
# Recovering the canonical residue coefficients from a valued series presentation
-/

@[expose] public section

noncomputable section

open HahnSeries BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K L M : Type} [Field K] [Field L] [Field M] {D : Scale K} {A : Subfield K}

def transport (e : L ≃+* M) : LaurentSeries L ≃+* LaurentSeries M where
  toFun x := x.map e
  invFun x := x.map e.symm
  left_inv x := by ext i; simp only [map_coeff,RingEquiv.symm_apply_apply]
  right_inv x := by ext i; simp only [map_coeff,RingEquiv.apply_symm_apply]
  map_mul' _ _ := HahnSeries.map_mul e.toRingHom.toNonUnitalRingHom
  map_add' _ _ := HahnSeries.map_add e.toRingHom.toAddMonoidHom

structure Completed (D : Scale K) (A : Subfield K) (L : Type) [Field L] where
  series : A ≃+* LaurentSeries L
  step : ℝ
  positive : 0 < step
  order : ∀ x : A, x ≠ 0 → D.Exact x ((series x).order * step)

namespace Completed

variable (H : Completed D A L)

theorem high (x : A) (t : ℝ) :
    D.high x t ↔ ∀ i : ℤ, i*H.step < t → (H.series x).coeff i = 0 := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
    exact ⟨fun _ _ _ => coeff_zero,fun _ => D.zero _⟩
  rw [(H.order x hx).iff]
  constructor
  · intro h i hi
    apply coeff_eq_zero_of_lt_order
    exact_mod_cast lt_of_mul_lt_mul_right (hi.trans_le h) H.positive.le
  intro h
  by_contra! ht
  exact hx (H.series.injective ((coeff_order_eq_zero.mp (h _ ht)).trans (map_zero _).symm))

def lift : L →+* A := H.series.symm.toRingHom.comp HahnSeries.C

theorem series_lift (c : L) : H.series (H.lift c) = HahnSeries.C c :=
  H.series.apply_symm_apply _

theorem integral (c : L) : D.high (H.lift c) 0 := by
  rw [H.high,H.series_lift]
  intro i hi
  have hn : i ≠ 0 := by intro h; rw [h,Int.cast_zero,zero_mul] at hi; exact lt_irrefl _ hi
  simp [hn]

theorem constants : D.Constants (A.subtype.comp H.lift) := ⟨H.integral⟩

def reduce : L →+* ground D A := H.constants.reduce.codRestrict (ground D A) (fun c =>
  ⟨H.constants.lift c,(H.lift c).property,rfl⟩)

theorem relation (x : A) (hx : D.high x 0) :
    H.reduce ((H.series x).coeff 0) = residue D A x x.property hx := by
  let c := (H.series x).coeff 0
  have he : D.high ((H.lift c:K) - (x:K)) H.step := by
    change D.high ((H.lift c - x : A):K) _
    rw [H.high,map_sub,H.series_lift]
    intro i hi
    rw [coeff_sub]
    have hl : (i:ℝ) < 1 := lt_of_mul_lt_mul_right (by simpa only [one_mul] using hi)
      H.positive.le
    have hh : i < 1 := by exact_mod_cast hl
    by_cases hz : i = 0
    · simp [hz,c]
    have hn : (i:ℝ) < 0 := by exact_mod_cast (show i < 0 by omega)
    rw [(H.high x 0).mp hx i (mul_neg_of_neg_of_pos hn H.positive)]
    simp [hz]
  apply Subtype.ext
  change D.red (D.inside (H.integral c)) = D.red (D.inside hx)
  rw [← sub_eq_zero,← map_sub]
  exact D.vanishes _ _ H.positive he

theorem onto : Function.Surjective H.reduce := by
  intro a
  obtain ⟨u,hu,hr⟩ := a.property
  let x : A := ⟨u,hu⟩
  refine ⟨(H.series x).coeff 0,?_⟩
  rw [H.relation x (D.nonnegative u)]
  exact Subtype.ext hr

def identify : L ≃+* ground D A := RingEquiv.ofBijective H.reduce ⟨H.reduce.injective,H.onto⟩

def expansion : Expansion D A where
  series := H.series.trans (transport H.identify)
  step := H.step
  positive := H.positive
  high x t := by
    rw [H.high]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    exact (map_eq_zero_iff H.identify H.identify.injective).symm
  constant := H.relation

end Completed

end BeyondBox.FibreFamily
