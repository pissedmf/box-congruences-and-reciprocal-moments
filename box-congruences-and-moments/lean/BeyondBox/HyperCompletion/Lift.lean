module

public import BeyondBox.HyperCompletion.Expand
public import BeyondBox.HyperCompletion.Weil

/-!
# The lifted unit graph at a composite modulus
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

variable {Q m : ℕ}

/-- A unit of the larger ring which inverts the reduced shift after including
the factor m / Q. -/
structure Lift (τ : ZMod Q) (m : ℕ) where
  dvd : Q ∣ m
  w : (ZMod m)ˣ
  inverse : τ * ZMod.castHom dvd (ZMod Q) (w : ZMod m) = (↑(m/Q) : ZMod Q)

variable [NeZero Q] [NeZero m]

theorem lift_exists (τ : ZMod Q) (hm : m = Q * Nat.gcd τ.val Q) :
    Nonempty (Lift τ m) := by
  obtain ⟨d, hd, u, hu, he⟩ := ZMod.eq_unit_mul_divisor τ
  have hr : Nat.gcd τ.val Q = d := by
    rw [he, val_gcd_mul d hu, Nat.gcd_eq_left hd]
  have h : Q ∣ m := ⟨d, by rw [hm, hr]⟩
  obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective h hu.unit⁻¹
  refine ⟨⟨h, w, ?_⟩⟩
  change τ * (ZMod.unitsMap h w : ZMod Q) = _
  have hq : m/Q = d := by rw [hm, hr, Nat.mul_div_cancel_left _ (NeZero.pos Q)]
  rw [hw, hq, he, mul_right_comm]
  exact (congrArg (fun z : ZMod Q => z * (d : ZMod Q)) hu.unit.mul_inv).trans (one_mul _)

theorem lift_exists_at {a : ℤ} (ha : IsCoprime a (Q : ℤ)) (t : ZMod Q)
    (hm : m = Q * Nat.gcd t.val Q) : Nonempty (Lift ((a : ZMod Q)*t) m) := by
  apply lift_exists
  have hu : IsUnit (a : ZMod Q) := (ZMod.unitOfIsCoprime a ha).isUnit
  have he := val_gcd_mul t.val hu
  rw [ZMod.natCast_zmod_val] at he
  rw [he, hm]

namespace Lift

variable {τ : ZMod Q} (L : Lift τ m)

def X (b : ZMod Q) : ZMod m := (L.w : ZMod m) - expand L.dvd b

def Y (c : ZMod Q) : ZMod m := (L.w : ZMod m) + expand L.dvd c

theorem X_injective : Function.Injective L.X := by
  intro b c h
  exact expand_injective L.dvd (sub_right_inj.mp h)

theorem Y_injective : Function.Injective L.Y := by
  intro b c h
  exact expand_injective L.dvd (add_left_cancel h)

theorem cross (b c : ZMod Q) :
    expand L.dvd (τ * b * c) * (L.w : ZMod m) = expand L.dvd b * expand L.dvd c := by
  rw [← expand_mul_cast, ← expand_mul_cast, show
    ZMod.castHom L.dvd (ZMod Q) (expand L.dvd c) = (↑(m/Q) : ZMod Q) * c by
      rw [expand, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val]]
  congr 1
  rw [← L.inverse]
  ring

/-- No coprimality of the index and the complementary divisor is needed. -/
theorem lifted_iff (b c : ZMod Q) :
    L.X b * L.Y c = (L.w : ZMod m)^2 ↔ c - b = τ*b*c := by
  conv_rhs => rw [← (expand_injective L.dvd).eq_iff, ← L.w.mul_left_inj, expand_sub, L.cross]
  unfold X Y
  constructor <;> intro e <;> linear_combination e

theorem graph_iff (p : Pair Q) :
    p ∈ graph τ ↔ L.X p.1 * L.Y p.2 = (L.w : ZMod m)^2 := by
  rw [mem_graph, L.lifted_iff]

theorem X_unit (p : Pair Q) (h : p ∈ graph τ) : IsUnit (L.X p.1) := by
  have hxy : IsUnit (L.X p.1 * L.Y p.2) := by
    rw [(L.graph_iff p).mp h]
    exact L.w.isUnit.pow 2
  exact isUnit_of_mul_isUnit_left hxy

theorem Y_value (p : Pair Q) (h : p ∈ graph τ) :
    L.Y p.2 = (L.w : ZMod m)^2 * (↑((L.X_unit p h).unit⁻¹) : ZMod m) := by
  rw [← (L.graph_iff p).mp h, mul_right_comm]
  have he : L.X p.1 * (↑((L.X_unit p h).unit⁻¹) : ZMod m) = 1 :=
    (L.X_unit p h).unit.mul_inv
  rw [he, one_mul]

theorem X_gcd (b : (ZMod Q)ˣ) :
    Nat.gcd m ((L.w : ZMod m) - L.X b).val = m / Q := by
  rw [X, sub_sub_cancel, Nat.gcd_comm, gcd_expand_unit]

theorem X_inverse {x : ZMod m} (hx : Nat.gcd m ((L.w : ZMod m) - x).val = m/Q) :
    ∃ b : (ZMod Q)ˣ, L.X b = x := by
  have he : m/Q ∣ ((L.w : ZMod m) - x).val := by rw [← hx]; exact Nat.gcd_dvd_right _ _
  obtain ⟨b, hb⟩ := (expand_image L.dvd _).mpr he
  have hc : Nat.gcd b.val Q = 1 := by
    rw [Nat.gcd_comm, ← hb, val_expand] at hx
    apply Nat.eq_of_mul_eq_mul_left (index_pos L.dvd)
    rw [← Nat.gcd_mul_left, Nat.div_mul_cancel L.dvd, hx, mul_one]
  refine ⟨ZMod.unitOfCoprime b.val hc, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val, X, hb, sub_sub_cancel]

theorem Y_inverse (x : (ZMod m)ˣ) (b : (ZMod Q)ˣ) (hb : L.X b = (x : ZMod m)) :
    ∃ c : (ZMod Q)ˣ, (b,c) ∈ graph τ := by
  let c := b * ZMod.unitsMap L.dvd (L.w * x⁻¹)
  refine ⟨c, (L.graph_iff (b,c)).mpr ?_⟩
  change L.X b * L.Y c = _
  rw [hb, Y, show (c : ZMod Q) = (b : ZMod Q) *
      ZMod.castHom L.dvd (ZMod Q) ((L.w * x⁻¹ : (ZMod m)ˣ) : ZMod m) from rfl,
    expand_mul_cast, Units.val_mul]
  have he : expand L.dvd (b : ZMod Q) = (L.w : ZMod m) - x := by
    rw [← hb, X, sub_sub_cancel]
  rw [he]
  linear_combination ((L.w : ZMod m) - x) * (L.w : ZMod m) * x.mul_inv

/-- Exact change of variables for arbitrary complex test weights. -/
theorem graph_sum (f : ZMod m → ZMod m → ℂ) :
    (∑ p ∈ graph τ, f (L.X p.1) (L.Y p.2)) =
      ∑ x ∈ (univ : Finset (ZMod m)ˣ).filter (fun (x : (ZMod m)ˣ) =>
          Nat.gcd m ((L.w : ZMod m) - (x : ZMod m)).val = m/Q),
        f (x : ZMod m) ((L.w : ZMod m)^2 * (↑(x⁻¹) : ZMod m)) := by
  apply sum_bij (fun p hp => (L.X_unit p hp).unit)
  · exact fun p _ => mem_filter.mpr ⟨mem_univ _, L.X_gcd p.1⟩
  · intro p hp s hs h
    apply Prod.ext
    · exact Units.ext (L.X_injective (congrArg Units.val h))
    · apply Units.ext
      apply L.Y_injective
      rw [L.Y_value p hp, L.Y_value s hs, h]
  · intro x hx
    obtain ⟨b, hb⟩ := L.X_inverse (mem_filter.mp hx).2
    obtain ⟨c, hc⟩ := L.Y_inverse x b hb
    exact ⟨(b,c), hc, Units.ext hb⟩
  · intro p hp
    rw [L.Y_value p hp]
    rfl

end Lift

end BeyondBox.HyperCompletion
