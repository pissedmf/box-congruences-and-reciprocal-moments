module

public import BeyondBox.HyperTranslate.Critical
public import BeyondBox.HyperTranslate.Boxes

/-!
# Box bounds for translated multiples of inverse residues
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open HyperCompletion

variable {q Q g x U D : ℕ} {a : ℤ} {L : ℕ → ℝ}

def span (x U g : ℕ) := (x+U)/g - x/g

theorem span_le (x : ℕ) (hg : 0 < g) (hU : g ≤ U) :
    (span x U g:ℝ) ≤ 2*(U:ℝ)/g := by
  have ht := Nat.div_le_div_right (show x ≤ x+U by omega) (c:=g)
  have hv := Nat.mod_add_div x g
  have hw := Nat.mod_lt x hg
  have hm := Nat.mul_div_le (x+U) g
  rw [le_div_iff₀ (by positivity : (0:ℝ) < g)]
  have he : span x U g * g ≤ 2*U := by
    rw [span, mul_comm, Nat.mul_sub]
    omega
  exact_mod_cast he

theorem unitsIn_card (Q x U g : ℕ) : (unitsIn Q x U g).card ≤ span x U g := by
  exact (card_filter_le _ _).trans_eq (Nat.card_Ioc _ _)

theorem span_le_modulus (x : ℕ) (hg : 0 < g) (hu : U ≤ Q*g) :
    span x U g ≤ Q := by
  have h := Nat.div_le_div_right (show x+U ≤ x+Q*g by omega) (c:=g)
  rw [Nat.add_mul_div_right _ _ hg] at h
  unfold span
  omega

theorem multiplier_unit (ha : IsCoprime a (Q:ℤ)) :
    IsUnit (a:ZMod Q) := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr ha.symm

theorem inverse_unit (ha : IsCoprime a (Q:ℤ)) {w : ℕ} (hw : w.Coprime Q) :
    IsUnit (inverse (Q:=Q) a w) := by
  have h := (multiplier_unit ha).mul ((ZMod.isUnit_iff_coprime _ _).mpr hw)
  exact isUnit_of_mul_isUnit_right (x:=(a:ZMod Q)*w)
    (by rw [inverse, ZMod.mul_inv_of_unit _ h]; exact isUnit_one)

theorem inverse_eq (ha : IsCoprime a (Q:ℤ)) {w : ℕ} (hw : w.Coprime Q) :
    (a:ZMod Q) * (w:ZMod Q) * inverse a w = 1 :=
  ZMod.mul_inv_of_unit _ ((multiplier_unit ha).mul ((ZMod.isUnit_iff_coprime _ _).mpr hw))

theorem hyperbola_inverse (ha : IsCoprime a (Q:ℤ)) {w : ℕ} (hw : w.Coprime Q)
    (k : ZMod Q) : (w:ZMod Q) * (k * inverse a w) = k * (a:ZMod Q)⁻¹ := by
  apply (multiplier_unit ha).mul_left_cancel
  linear_combination k * inverse_eq ha hw - k * ZMod.mul_inv_of_unit _ (multiplier_unit ha)

def nearInverse (x U g : ℕ) (a : ℤ) (k z : ZMod Q) (D : ℕ) : Finset ℕ :=
  (unitsIn Q x U g).filter fun w => ∃ i ∈ segmentN D, k * inverse a w = z + (i:ZMod Q)

theorem nearInverse_le [NeZero Q] (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (ha : IsCoprime a (Q:ℤ)) {k : ZMod Q} (hk : IsUnit k)
    (x U g : ℕ) (z : ZMod Q) (D : ℕ) :
    ((nearInverse x U g a k z D).card:ℝ) ≤ 2*L Q*(1+(span x U g:ℝ)*D/Q) := by
  let c := k * (a:ZMod Q)⁻¹
  let S := nearInverse x U g a k z D
  have he : ∀ w : ℕ, ∃ i : ℕ, w ∈ S → i ∈ segmentN D ∧ k * inverse a w = z + (i:ZMod Q) := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨i,hi,hi'⟩ := (mem_filter.mp hw).2
      exact ⟨i, fun _ => ⟨hi, hi'⟩⟩
    exact ⟨0, fun hw' => False.elim (hw hw')⟩
  choose pick hp using he
  refine le_trans ?_ (box_any hl h hq ((x/g:ℕ):ZMod Q) z
    (hk.mul (ZMod.isUnit_inv (multiplier_unit ha))) (span x U g) D)
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun w => (w-x/g, pick w)) ?_ ?_)
  · intro w hw
    obtain ⟨hr,hc⟩ := mem_filter.mp (mem_filter.mp hw).1
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by change 1 ≤ w-x/g ∧ w-x/g ≤ span x U g; unfold span; omega), (hp w hw).1⟩, ?_⟩
    change ((x/g:ℕ) + ((w-x/g:ℕ):ZMod Q)) * (z + (pick w:ZMod Q)) = c
    rw [← Nat.cast_add, Nat.add_sub_of_le h₁.le, ← (hp w hw).2]
    exact hyperbola_inverse ha hc k
  · intro w hw w' hw' he'
    have hh := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hw).1).1).1
    have hh' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hw').1).1).1
    have hw'' : w-x/g = w'-x/g := congrArg Prod.fst he'
    omega

end BeyondBox.HyperTranslate
