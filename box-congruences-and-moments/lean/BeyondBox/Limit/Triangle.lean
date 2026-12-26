module

public import BeyondBox.Limit.Strip

/-!
# Jordan content of the exact half-closed difference triangle
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {s z d e : ℝ} {n : ℕ}

def shape (t : ℝ) := 2*t-t^2

theorem stairs (hd : 0 < d) (hn : n*d ≤ 1) :
    ∃ f g, Step 2 f (shape (n*d)-n*d*d) ∧ Step 2 g (shape (n*d)+n*d*d) ∧
      ∀ x y : ℝ, 0 < x → 0 < y → f x y ≤ cut (n*d) x y ∧ cut (n*d) x y ≤ g x y := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,shape,sub_zero,mul_zero,add_zero,zero_pow (by decide : 2≠0)]
    refine ⟨_,_,Step.zero,Step.zero,?_⟩
    intro x y hx hy
    simp [cut,hx.not_ge]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    obtain ⟨f,g,hf,hg,hh⟩ := ih (by linarith)
    have hp : 0 ≤ n*d := by positivity
    have ht : n*d ≤ n*d+d := by linarith
    have ha := strip_step hp ht hn (by positivity : 0 ≤ n*d+d) hn
    have hb := strip_step hp ht hn hp (by linarith)
    rw [show shape (n*d+d) - (n*d+d)*d =
      (shape (n*d)-n*d*d) + (n*d+d-n*d)*(2-2*(n*d+d)) by unfold shape; ring,
      show shape (n*d+d) + (n*d+d)*d =
      (shape (n*d)+n*d*d) + (n*d+d-n*d)*(2-2*(n*d)) by unfold shape; ring]
    refine ⟨_,_,hf.add ha,hg.add hb,?_⟩
    intro x y hx hy
    have h := hh x y hx hy
    have hu := one_strip ht hx hy
    constructor <;> linarith

theorem area : Jordan triangle 2 1 := by
  constructor
  · intro x y hx hy h
    unfold triangle at h
    constructor <;> linarith
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hp := (by positivity : 0 < 1/ε).trans hn
  have hh : (n:ℝ)*(1/n) = 1 := by field_simp
  obtain ⟨f,g,hf,hg,hu⟩ := stairs (by positivity : 0 < 1/(n:ℝ)) hh.le
  rw [hh] at hf hg hu
  have he' : (1:ℝ)/n < ε := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ he).mp hn
  refine ⟨f,g,_,_,hf,hg,by unfold shape; linarith,by unfold shape; linarith,?_⟩
  intro x y hx hy
  have hi : cut 1 x y = mark triangle x y := by
    unfold cut mark triangle
    grind
  rw [← hi]
  exact hu _ _ hx hy

end Limit

end BeyondBox.Pairs
