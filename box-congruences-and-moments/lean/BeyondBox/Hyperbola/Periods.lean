module

public import BeyondBox.Hyperbola.Unit

/-!
# Extending the unit estimate to long boxes one side at a time
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

variable {D W : ℝ}

theorem cut_box (a h : ℤ) (q : ℕ) (hx : x ≤ U) (hX : U ≤ X) (y Y : ℝ) :
    count a h q x X y Y = count a h q x U y Y + count a h q U X y Y := by
  have hl := Nat.floor_mono hx
  have hu := Nat.floor_mono hX
  have he : box a h q x X y Y = box a h q x U y Y ∪ box a h q U X y Y := by
    ext ⟨i,k⟩
    simp only [mem_union,mem_box,strip,mem_Ioc]
    grind
  have hd : Disjoint (box a h q x U y Y) (box a h q U X y Y) := by
    rw [disjoint_left]
    rintro ⟨i,k⟩ hl hu
    exact (mem_Ioc.mp (mem_box.mp hu).1).1.not_ge (mem_Ioc.mp (mem_box.mp hl).1).2
  rw [count,count,count,he,card_union_of_disjoint hd,Nat.cast_add]

theorem reflect (a h : ℤ) (q : ℕ) (x X y Y : ℝ) :
    count a h q x X y Y = count a h q y Y x X := by
  unfold count
  congr 1
  apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap)
  all_goals
    rintro ⟨i,k⟩ hp
    simp only [mem_box,Prod.swap_prod_mk,congr] at hp ⊢
  all_goals
    rw [mul_right_comm] at hp
    exact ⟨hp.2.1,hp.1,hp.2.2⟩

theorem stretch (hq : 0 < q) (hw : 0 ≤ W)
    (hh : ∀ x X : ℝ, 0 ≤ x → x ≤ X → X-x ≤ q →
      |count a h q x X y Y - (X-x)*(Y-y)*D| ≤ W)
    (hx : 0 ≤ x) (hX : x ≤ X) :
    |count a h q x X y Y - (X-x)*(Y-y)*D| ≤ (1+X/q)*W := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  suffices ∀ n : ℕ, ∀ X : ℝ, x ≤ X → X-x ≤ n*q →
      |count a h q x X y Y - (X-x)*(Y-y)*D| ≤ n*W by
    have hi := Nat.ceil_lt_add_one (div_nonneg (hx.trans hX) hp.le)
    apply le_trans (this ⌈X/q⌉₊ X hX (by
      linarith [(div_le_iff₀ hp).mp (Nat.le_ceil (X/q))]))
    exact mul_le_mul_of_nonneg_right (by linarith) hw
  intro n
  induction n with
  | zero =>
    intro X hl hu
    rw [Nat.cast_zero,zero_mul] at hu
    have he : X = x := by linarith
    simp [he,count,box,domain,strip]
  | succ n ih =>
    intro X hl hu
    rw [Nat.cast_succ] at hu ⊢
    rcases le_total (X-x) (q:ℝ) with hv|hv
    · exact (hh _ _ hx hl hv).trans (le_mul_of_one_le_left hw (by simp))
    have hl' : x ≤ X-q := by linarith
    have h₁ := ih (X-q) hl' (by linarith)
    have h₂ := hh (X-q) X (hx.trans hl') (by linarith) (by linarith)
    rw [cut_box a h q hl' (by linarith : X-q ≤ X)]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

end Hyperbola

end BeyondBox.Pairs
