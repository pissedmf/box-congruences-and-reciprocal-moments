module

public import BeyondBox.Limit.Multiple

/-!
# Equal parity and the factor one half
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

variable {p q m : ℕ}

def equal (P : ℕ → Prop) (X : ℝ) :=
  (tri P X).filter (fun v => v.1 % 2 = v.2 % 2)

theorem parity (P : ℕ → Prop) (X : ℝ) :
    ((equal P X).card:ℝ) =
      (sector P X 1 1).card - ((sector P X 2 1).card:ℝ) -
      (sector P X 1 2).card + 2 * (sector P X 2 2).card := by
  unfold equal sector
  simp only [← sum_boole,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [one_dvd,true_and,and_true,ite_true]
  split_ifs <;> first | norm_num1; done | omega

def Dilations (α : ℝ) := ∀ d : ℕ, 0 < d → Law (constant (α*d))

theorem Below.dilations (h : Below α) (m : Mertens) (a : Tail.Mean) : Dilations α :=
  fun _ hd => irrational m a (h.times hd.ne')

theorem Dilations.subtriangle (h : Dilations α) (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u P, ArcTest α u (c/X) P →
      |((sector P X p q).card:ℝ)/X - c*(1/((p:ℝ)*q))| < ε := by
  have hi := h _ (Nat.mul_pos hp hq)
  have hh := area.scale (by exact_mod_cast hp : (1:ℝ) ≤ p) (by exact_mod_cast hq : (1:ℝ) ≤ q)
  filter_upwards [hh.limit hi hc he,eventually_gt_atTop (0:ℝ)] with X hz hx
  intro u P hP
  rw [detach P hp hq hx]
  exact hz _ rfl u _ (hP.lift p q)

theorem subtriangle (m : Mertens) (a : Tail.Mean) (h : Below α) (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u P, ArcTest α u (c/X) P →
      |((sector P X p q).card:ℝ)/X - c*(1/((p:ℝ)*q))| < ε :=
  (h.dilations m a).subtriangle hp hq hc he

theorem Dilations.same (h : Dilations α) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u P, ArcTest α u (c/X) P →
      |((equal P X).card:ℝ)/X - c/2| < ε := by
  have hh {p q : ℕ} := Dilations.subtriangle (p:=p) (q:=q) h (c:=c) (ε:=ε/5)
  have hε : 0 < ε/5 := by positivity
  have h₁ : 0 < (1:ℕ) := by decide
  have h₂ : 0 < (2:ℕ) := by decide
  filter_upwards [hh h₁ h₁ hc hε, hh h₂ h₁ hc hε, hh h₁ h₂ hc hε, hh h₂ h₂ hc hε]
    with X h₀₀ h₁₀ h₀₁ h₁₁
  intro u P hP
  have e₀ := abs_lt.mp (h₀₀ u P hP)
  have e₁ := abs_lt.mp (h₁₀ u P hP)
  have e₂ := abs_lt.mp (h₀₁ u P hP)
  have e₃ := abs_lt.mp (h₁₁ u P hP)
  norm_num at e₀ e₁ e₂ e₃
  rw [parity,add_div,sub_div,sub_div,mul_div_assoc,abs_lt]
  constructor <;> linarith

theorem same (m : Mertens) (a : Tail.Mean) (h : Below α) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u P, ArcTest α u (c/X) P →
      |((equal P X).card:ℝ)/X - c/2| < ε :=
  (h.dilations m a).same hc he

end Limit

end BeyondBox.Pairs
