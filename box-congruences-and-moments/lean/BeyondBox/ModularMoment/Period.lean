module

public import BeyondBox.ModularMoment.Squares

/-!
# The normalized sixth moment and invariance of a complete period
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {q : ℕ}

/-- Equation (8), averaged over the q squared ordinary representatives.
All three constants precede the denominator, length and unit. -/
def CenteredSixth : Prop :=
  ∃ η δ C : ℝ, 0 < η ∧ 0 < δ ∧ 0 < C ∧
    ∀ᶠ q : ℕ in atTop, Odd q → ∀ (H : ℕ), Band δ q H →
      ∀ c : ℤ, IsCoprime c (q:ℤ) →
        sixth c q H 0 0 / (q:ℝ)^2 ≤ C * (q:ℝ)^(-η) * scale q H ^ 4

theorem complete (f : ℕ → ℝ) (h : ∀ n, f (n+q) = f n) (u : ℕ) :
    ∑ i ∈ range q, f (u+i) = ∑ i ∈ range q, f i := by
  induction u with
  | zero => simp
  | succ u ih =>
    have he := sum_range_succ' (fun i => f (u+i)) q
    rw [sum_range_succ,h,add_zero] at he
    rw [← ih]
    simpa only [Nat.succ_add,Nat.add_succ] using (add_right_cancel he).symm

theorem translate (c : ℤ) (q H u v : ℕ) : sixth c q H u v = sixth c q H 0 0 := by
  have hx (i j : ℕ) : discrepancy c q H (i+q) j = discrepancy c q H i j := by
    unfold discrepancy
    congr 1
    simpa using (period_xy (a:=1) (c:=c) (q:=q) (u:=i) (v:=j) (H:=H) (K:=H) 1 0).symm
  have hy (i j : ℕ) : discrepancy c q H i (j+q) = discrepancy c q H i j := by
    unfold discrepancy
    congr 1
    simpa using (period_xy (a:=1) (c:=c) (q:=q) (u:=i) (v:=j) (H:=H) (K:=H) 0 1).symm
  let f (i : ℕ) := ∑ j ∈ range q, |discrepancy c q H i (v+j)|^6
  have hf (i : ℕ) : f (i+q) = f i := by simp only [f,hx]
  simp only [sixth,zero_add]
  refine (complete f hf u).trans (sum_congr rfl fun i _ => ?_)
  exact complete (fun j => |discrepancy c q H i j|^6) (fun j => by rw [hy]) v

theorem CenteredSixth.input (h : CenteredSixth) : SixthInput := by
  obtain ⟨η,δ,C,hη,hδ,hC,h⟩ := h
  refine ⟨η,δ,C,hη,hδ,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with q hq hp
  intro ho H hH c hc x y
  rw [translate]
  exact (div_le_iff₀ (by positivity : 0 < (q:ℝ)^2)).mp (hq ho H hH c hc)

end BeyondBox.ModularMoment.Pair
