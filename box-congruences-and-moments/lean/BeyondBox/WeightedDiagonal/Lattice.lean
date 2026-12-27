module

public import BeyondBox.WeightedDiagonal.Axes

/-!
# Simultaneous residue classes in the rational weighted box
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter
namespace Rational

variable {a M : ℕ} (L : Level a) {ε H : ℝ}

def residue (i : Place M) (x : Point 1) : TripleCell i.val :=
  (((x 0 : ℤ), (x 1 : ℤ)), (x 2 : ℤ))

theorem cell_volume (T : Finset (Place L.m)) :
    (ε/4/L.m)^3 * H^5 /
      (∏ i ∈ T, (((univ : Finset (TripleCell i.val)).card : ℕ) : ℝ)) =
    (ε/4*H/joint T) * (ε/4*H/joint T) * (ε/4*H^3/joint T) := by
  have hc : (∏ i ∈ T, (((univ : Finset (TripleCell i.val)).card : ℕ) : ℝ)) =
      (((∏ i ∈ T, i.val^2 : ℕ) : ℝ))^3 := by
    rw [Nat.cast_prod, ← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    simp only [card_univ, TripleCell,BaseCell,Fintype.card_prod,ZMod.card,Nat.cast_mul]
    ring
  rw [hc, joint, Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem axis_lower {C X : ℝ} (r : ℕ) (T : Finset (Place L.m))
    (u : ∀ i : T, ZMod (i.val.val^2))
    (hε : 0 < ε) (hX : 0 < X) (h : 8*(joint T : ℝ)/ε ≤ X) :
    ∃ U : Finset ℤ, ε/4*X/joint T ≤ U.card ∧
      ∀ x ∈ U, x ∈ strip C (ε/2*X) L.m r ∧ ∀ i : T, (x : ZMod (i.val.val^2)) = u i := by
  obtain ⟨z,hz⟩ := coordinate_crt T r u
  let U := strip C (ε/2*X) (joint T) z
  refine ⟨U,?_,?_⟩
  · have hj := joint_pos L.pos T
    have h₀ : 2 ≤ ε/4*X/joint T := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(div_le_iff₀ hε).mp h]
    refine le_trans ?_ (strip_card (C := C) (r := z) hj (show 0 ≤ ε/2*X by positivity)).1
    rw [show ε/2*X/joint T = 2*(ε/4*X/joint T) by ring]
    linarith
  · intro x hx
    obtain ⟨h₁,h₂⟩ := hz x (mem_filter.mp hx).2
    exact ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,h₁⟩,h₂⟩

theorem joint_lower (hε : 0 < ε) (T : Finset (Place L.m)) :
    ∀ᶠ H : ℝ in atTop, ∀ y : (i : T) → TripleCell i.val.val,
      (ε/4/L.m)^3 * H^5 / (∏ i ∈ T, ((univ : Finset (TripleCell i.val)).card : ℝ)) ≤
      (((box L ε H).filter fun x => ∀ i : T, residue i.val x = y i).card : ℝ) := by
  filter_upwards [box_eventually L hε,eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (8 * (joint T : ℝ) / ε)] with H hbox hH h y
  have hh : 0 < H := by linarith
  obtain ⟨D,hd,hd'⟩ := axis_lower L (C := H) L.d T (fun i => (y i).1.1) hε hh h
  obtain ⟨U,hu,hu'⟩ := axis_lower L (C := 0) L.u T (fun i => (y i).1.2) hε hh h
  obtain ⟨V,hv,hv'⟩ := axis_lower L (C := 2*H^3) L.v T (fun i => (y i).2)
    hε (pow_pos hh 3) (h.trans (le_self_pow₀ hH (by decide)))
  have hi : product D U V ⊆ (box L ε H).filter fun x =>
      ∀ i : T, residue i.val x = y i := by
    rw [hbox]
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := (mem_product_box D U V x).mp hx
    obtain ⟨hd₀,hd₁⟩ := hd' _ h₁
    obtain ⟨hu₀,hu₁⟩ := hu' _ h₂
    obtain ⟨hv₀,hv₁⟩ := hv' _ h₃
    exact mem_filter.mpr ⟨(mem_product_box _ _ _ _).mpr ⟨hd₀,hu₀,hv₀⟩,
      fun i => Prod.ext (Prod.ext (hd₁ i) (hu₁ i)) (hv₁ i)⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hi))
  rw [cell_volume L T,card_product_box,Nat.cast_mul,Nat.cast_mul]
  gcongr

theorem small_modulus (hH : 1 ≤ H) {p : ℕ} (hp : (p : ℝ) ≤ H^((1:ℝ)/8)) :
    ((p^2 : ℕ) : ℝ) ≤ H := by
  have hh : 0 < H := by linarith
  rw [Nat.cast_pow]
  calc
    _ ≤ (H^((1:ℝ)/8))^2 := pow_le_pow_left₀ (by positivity) hp _
    _ ≤ H := by
      rw [← Real.rpow_mul_natCast hh.le]
      exact Real.rpow_le_self_of_one_le hH (by norm_num)

theorem axis_upper {C X : ℝ} (r : ℕ) {m : ℕ} (z : ZMod m)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hm : 0 < m) (h : (m : ℝ) ≤ X) :
    (((strip C (ε/2*X) L.m r).filter fun x : ℤ => (x : ZMod m) = z).card : ℝ) ≤
      2 * X/m := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hx := hm'.trans_le h
  refine (strip_upper hm (by positivity) z).trans ?_
  rw [div_add_one hm'.ne',div_le_div_iff_of_pos_right hm']
  nlinarith

theorem single_upper (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ H : ℝ in atTop, ∀ i ∈ cutoff L.m H, ∀ y : TripleCell i.val,
      (((box L ε H).filter fun x => residue i x = y).card : ℝ) ≤
        8 * H^5 / (univ : Finset (TripleCell i.val)).card := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH i hi y
  have hm := small_modulus hH ((mem_cutoff H i).mp hi)
  have hp : 0 < i.val^2 := pow_pos i.property.1.pos _
  let D := (dStrip L ε H).filter fun z : ℤ => (z : ZMod (i.val^2)) = y.1.1
  let U := (uStrip L ε H).filter fun z : ℤ => (z : ZMod (i.val^2)) = y.1.2
  let V := (vStrip L ε H).filter fun z : ℤ => (z : ZMod (i.val^2)) = y.2
  have hd : (D.card : ℝ) ≤ 2*H/(i.val^2 : ℕ) := axis_upper L L.d _ hε hε' hp hm
  have hu : (U.card : ℝ) ≤ 2*H/(i.val^2 : ℕ) := axis_upper L L.u _ hε hε' hp hm
  have hv : (V.card : ℝ) ≤ 2*H^3/(i.val^2 : ℕ) :=
    axis_upper L L.v _ hε hε' hp (hm.trans (le_self_pow₀ hH (by decide)))
  have hsub : (box L ε H).filter (fun x => residue i x = y) ⊆ product D U V := by
    intro x hx
    obtain ⟨hbx,rfl⟩ := mem_filter.mp hx
    obtain ⟨_,_,h₁,h₂,h₃⟩ := box_mem L hbx
    exact (mem_product_box _ _ _ _).mpr ⟨mem_filter.mpr ⟨h₁,rfl⟩,
      mem_filter.mpr ⟨h₂,rfl⟩,mem_filter.mpr ⟨h₃,rfl⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [card_product_box,Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul hd hu (by positivity) (by positivity)) hv
    (by positivity) (by positivity)).trans_eq ?_
  simp only [card_univ,TripleCell,BaseCell,Fintype.card_prod,ZMod.card,Nat.cast_mul,
    div_eq_mul_inv,mul_inv_rev]
  ring

end Rational

end BeyondBox.WeightedDiagonal
