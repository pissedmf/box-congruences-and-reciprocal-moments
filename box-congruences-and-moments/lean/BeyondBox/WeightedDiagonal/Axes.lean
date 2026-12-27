module

public import BeyondBox.WeightedDiagonal.Rational
public import BeyondBox.WeightedDiagonal.Level

/-!
# A concrete weighted box on the chosen real chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Icosahedron Filter
namespace Rational

def triple (t : (ℤ × ℤ) × ℤ) : Point 1 := ![t.1.1,t.1.2,t.2]

theorem triple_injective : Function.Injective triple := by
  intro t u h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (congrFun h 2)

def product (D U V : Finset ℤ) := ((D ×ˢ U) ×ˢ V).image triple

theorem mem_product_box (D U V : Finset ℤ) (x : Point 1) :
    x ∈ product D U V ↔ x 0 ∈ D ∧ x 1 ∈ U ∧ x 2 ∈ V := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    exact ⟨(mem_product.mp h₁).1,(mem_product.mp h₁).2,h₂⟩
  · rintro ⟨hd,hu,hv⟩
    exact mem_image.mpr ⟨((x 0,x 1),x 2),mem_product.mpr ⟨mem_product.mpr ⟨hd,hu⟩,hv⟩,
      by funext i; fin_cases i <;> rfl⟩

theorem card_product_box (D U V : Finset ℤ) :
    (product D U V).card = D.card * U.card * V.card := by
  rw [product,card_image_of_injective _ triple_injective,card_product,card_product]

variable {a : ℕ} (L : Level a) {ε H : ℝ}

def dStrip (ε H : ℝ) := strip H (ε/2*H) L.m L.d
def uStrip (ε H : ℝ) := strip 0 (ε/2*H) L.m L.u
def vStrip (ε H : ℝ) := strip (2*H^3) (ε/2*H^3) L.m L.v

def box (ε H : ℝ) : Finset (Point 1) :=
  if 1 < H ∧ 1 < ε/2*H then product (dStrip L ε H) (uStrip L ε H) (vStrip L ε H)
  else ∅

theorem box_eventually (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, box L ε H =
      product (dStrip L ε H) (uStrip L ε H) (vStrip L ε H) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),eventually_gt_atTop (1 / (ε/2))]
    with H hh h'
  unfold box
  exact ite_eq_left ⟨hh,(div_lt_iff₀' (by positivity)).mp h'⟩

theorem box_mem {x : Point 1} (hx : x ∈ box L ε H) :
    1 < H ∧ 1 < ε/2*H ∧ x 0 ∈ dStrip L ε H ∧
      x 1 ∈ uStrip L ε H ∧ x 2 ∈ vStrip L ε H := by
  unfold box at hx
  split at hx
  · rename_i h
    exact ⟨h.1,h.2,(mem_product_box _ _ _ _).mp hx⟩
  · simp at hx

theorem box_near (hε : 0 < ε) {x : Point 1} (hx : x ∈ box L ε H) : Near ε H x := by
  obtain ⟨hH,h',hd,hu,hv⟩ := box_mem L hx
  obtain ⟨hd₁,hd₂,_⟩ := strip_range hd
  obtain ⟨hu₁,hu₂,_⟩ := strip_range hu
  obtain ⟨hv₁,hv₂,_⟩ := strip_range hv
  have hp : 0 < H := by linarith
  have hv' : 1 < ε/2*H^3 := h'.trans_le
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hH.le (by decide)) (by positivity))
  constructor
  · rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith
  · rw [abs_lt,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith
  · have hp' : 0 < H^3 := by positivity
    rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp',div_lt_iff₀ hp']
    constructor <;> linarith

theorem box_congruences {x : Point 1} (hx : x ∈ box L ε H) :
    Congruences a (x 0) (x 1) (x 2) := by
  obtain ⟨_,_,hd,hu,hv⟩ := box_mem L hx
  have hm : (12 : ℤ) ∣ L.m := by
    exact_mod_cast dvd_trans (by decide : 12 ∣ 60) L.divisible
  have h₁ := (strip_range hd).2.2.of_dvd hm
  have h₂ := (strip_range hu).2.2.of_dvd hm
  have h₃ := (strip_range hv).2.2.of_dvd hm
  exact ⟨(h₂.trans L.fixed.u_eq).trans h₁.symm,
    (h₃.trans L.fixed.v_eq).trans (h₁.pow 3).symm,
    (h₁.of_dvd (by decide : (3 : ℤ) ∣ 12)).trans L.fixed.mod_three,
    (h₁.of_dvd (by decide : (4 : ℤ) ∣ 12)).trans L.fixed.mod_four⟩

theorem divides_branch {x : Point 1} {p : ℕ} (hv : 0 < value x) (hp : p ∣ value x) :
    (p : ℤ) ∣ R (x 0) (x 1) (x 2) := by
  have h : (value x : ℤ) = -R (x 0) (x 1) (x 2) := by unfold value at *; omega
  rw [← dvd_neg,← h]
  exact_mod_cast hp

theorem outside_level {x : Point 1} {p : ℕ} (hx : x ∈ box L ε H)
    (hp : p.Prime) (hr : (p : ℤ) ∣ R (x 0) (x 1) (x 2)) : ¬p ∣ L.m := by
  intro hm
  obtain ⟨_,_,hd,hu,hv⟩ := box_mem L hx
  have hm' : (p : ℤ) ∣ L.m := by exact_mod_cast hm
  have he : (p : ℤ) ∣ R (L.d : ℤ) L.u L.v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, SquareAlgebra.cast_R,
      ← (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((strip_range hd).2.2.of_dvd hm'),
      ← (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((strip_range hu).2.2.of_dvd hm'),
      ← (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((strip_range hv).2.2.of_dvd hm'),
      ← SquareAlgebra.cast_R,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hr
  have h' : p ∣ branch L.d L.u L.v := by
    simpa only [Int.natAbs_natCast,branch] using Int.natAbs_dvd_natAbs.mpr he
  have h := Nat.dvd_gcd hm h'
  rw [L.unit.gcd_eq_one] at h
  exact hp.not_dvd_one h

end Rational

end BeyondBox.WeightedDiagonal
