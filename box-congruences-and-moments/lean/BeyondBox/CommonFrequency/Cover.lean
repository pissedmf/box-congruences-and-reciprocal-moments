module

public import BeyondBox.CommonFrequency.Excluded

/-!
# Both translations outside a single exceptional set
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q H K r a : ℕ} {B s : ℝ} [NeZero q]

theorem interval_sum {β : Type*} [AddCommMonoid β] (z n : ℕ) (f : ℕ → β) :
    ∑ i ∈ Ioc z (z+n), f i = ∑ i ∈ segmentN n, f (z+i) := by
  symm
  refine sum_bij' (fun i _ => z+i) (fun j _ => j-z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro j hj
    have := mem_Ioc.mp hj
    exact mem_Icc.mpr (by omega)
  · intro i _
    omega
  · intro j hj
    have := mem_Ioc.mp hj
    omega

theorem row_periodic (z n a R : ℕ) :
    (row (Ioc z (z+n)) R a : ZMod q → ℝ) = row (Ioc (z%q) (z%q+n)) R a := by
  funext v
  unfold row raw
  rw [← sum_boole,← sum_boole,sum_product,sum_product]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [interval_sum,interval_sum]
  simp only [Nat.cast_add,← ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem both_translations (hH : 0 < H) (hHq : H ≤ q)
    (ha : a < q) (hc : a.Coprime q) (hg : a ∉ allFlagged q H r K B)
    (hs : 0 < s) (hle : s ≤ 1)
    (hb : B < (49/512 : ℝ) * s^3 * (H/(q : ℝ)) * ((H : ℝ)^2/q)^2)
    (z n L R : ℕ) (hn : n ≤ H) (hL : L ≤ H) (hr : r ≤ R) (hK : R ≤ K)
    (y : ZMod q) :
    |window (row (Ioc z (z+n)) R a) L y - (n : ℝ)/q*L| < s * (H : ℝ)^2 / q := by
  let j := z%q/H
  let i := z%q%H
  have hi : i < H := Nat.mod_lt _ hH
  have hj : j ∈ range (q/H+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt z (NeZero.pos q)).le))
  have he : H*j + i = z%q := by
    rw [add_comm]
    exact Nat.mod_add_div _ _
  have hg' : a ∉ flagged q (H*j) (2*H) r K B :=
    fun h => hg (mem_biUnion.mpr ⟨j,hj,h⟩)
  have hx : Choice.valid ⟨i,n,L,R⟩ (2*H) r K :=
    ⟨by change i+n ≤ 2*H; omega,by change L ≤ 2*H; omega,hr,hK⟩
  rw [row_periodic,← he]
  exact cubic hx hn hL hH hHq ha hc hg' y hs hle hb

end BeyondBox.CommonFrequency
