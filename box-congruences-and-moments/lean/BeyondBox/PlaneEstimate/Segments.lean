module

public import BeyondBox.PlaneEstimate.Tiles

/-!
# Many coincident residues from a collision in a shortened box
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.PlaneEstimate

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Finite W]
  {h : Widths ι} {q : ℕ}

def segment (x y : ι → ℤ) (n : Fin (q+1)) :=
  n.val • x + (q-n.val) • y

omit [Fintype ι] [DecidableEq ι] in
theorem segment_inj {x y : ι → ℤ} (he : x ≠ y) :
    Function.Injective (segment (q := q) x y) := by
  intro n m hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have h := congrFun hn i
  simp only [segment,Pi.add_apply,Pi.smul_apply] at h
  simp only [nsmul_eq_mul,
    Nat.cast_sub (Nat.le_of_lt_succ n.isLt),Nat.cast_sub (Nat.le_of_lt_succ m.isLt)] at h
  have hh : ((n.val:ℤ)-m.val)*(x i-y i) = 0 := by linear_combination h
  exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp
    ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hi))))

theorem segment_mem {x y : ι → ℤ} {hq : 0 < q} (hx : x ∈ (cut h q hq).grid)
    (hy : y ∈ (cut h q hq).grid) (n : Fin (q+1)) : segment x y n ∈ h.grid := by
  refine (h.mem_grid _).mpr fun i => ?_
  let g := cut h q hq
  have hx' := (g.mem_grid _).mp hx i
  have hy' := (g.mem_grid _).mp hy i
  have hp := g.pos i
  have hn := Nat.le_of_lt_succ n.isLt
  have hr : (q:ℤ)*(g.side i-1:ℤ) < h.side i := by
    have ht := Int.ofNat_lt.mpr (show q*(g.side i-1) < h.side i from (cut_bounds h hq i).1)
    rwa [Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one] at ht
  simp only [segment,Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg (by positivity) hx'.1) (mul_nonneg (by positivity) hy'.1)
  refine lt_of_le_of_lt ((add_le_add
    (mul_le_mul_of_nonneg_left (show x i ≤ (g.side i:ℤ)-1 by omega) (Int.natCast_nonneg n.val))
    (mul_le_mul_of_nonneg_left (show y i ≤ (g.side i:ℤ)-1 by omega)
      (Int.natCast_nonneg (q-n.val)))).trans_eq ?_) hr
  rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le hn]

theorem proper_cut (a : (ι → ℤ) →+ W) (t : ℝ) (hq : 0 < q)
    (hb : phi h.grid a t ≤ q) : Set.InjOn a (cut h q hq).grid := by
  intro x hx y hy he
  by_contra hne
  let f := segment (q := q) x y
  have hs : univ.image f ⊆ slice h.grid a ⊥ (q • a y) := by
    intro v hv
    obtain ⟨n,_,rfl⟩ := mem_image.mp hv
    apply mem_slice.mpr
    refine ⟨segment_mem hx hy n,?_⟩
    rw [show f n = segment x y n from rfl,segment,map_add,map_nsmul,map_nsmul,he,← add_smul,
      Nat.add_sub_of_le (Nat.le_of_lt_succ n.isLt),sub_self]
    exact zero_mem _
  have ht : ((univ.image f).card : ℝ) ≤ q := by
    refine le_trans (Nat.cast_le.mpr (card_le_card hs)) ?_
    simpa [Lattice.charge] using (slice_le h.grid a t ⊥ (q • a y)).trans hb
  rw [card_image_of_injective _ (segment_inj hne),card_univ,Fintype.card_fin,Nat.cast_le] at ht
  exact Nat.not_succ_le_self _ ht

end BeyondBox.PlaneEstimate
