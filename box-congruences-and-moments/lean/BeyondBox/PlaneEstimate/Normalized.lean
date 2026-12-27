module

public import BeyondBox.PlaneEstimate.Proper

/-!
# Reduction of normalized measurements to proper grids
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.PlaneEstimate

variable {D : Fin 2 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {d : ℕ} {θ : Fin 2 → ℝ}

theorem normalize (h : StrictBoxes D d) (α : ℝ) (ha : 0 < α)
    (ht : ∀ i, 0 < θ i) (hr : ∀ i, ∃ q : ℚ, θ i = q) (hs : θ 0 + θ 1 < 1) :
    ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧
      ∀ (p : ℕ) [Fact p.Prime] (a : Maps D PlaneRows p) (G : MvPolynomial (Fin 2) (ZMod p)),
      G.totalDegree ≤ d →
      Normalized a θ (fun z => Regular k G (coord z)) (A * (p:ℝ)^α) := by
  obtain ⟨k,C,hC,hq⟩ := h α ha θ ht hr hs
  have hc : 0 ≤ ∏ i, cost (D i) := prod_nonneg fun i _ => by unfold cost; positivity
  refine ⟨k,(∏ i, cost (D i)) * C,by positivity,?_⟩
  intro p hp a G hG s _ hd b E he hv
  have ht' (i : Fin 2) : θ i ≤ 1 := by fin_cases i <;> simp <;> linarith [ht 0,ht 1]
  choose g T hg hT hi hsize using fun i =>
    proper_cover (a i) (ht i).le (ht' i) (hd i)
  have hb : (E.card : ℝ) ≤ (Fintype.piFinset T).card * (C * (p:ℝ)^α) := by
    refine (Covers.blocks hg).bound E he ?_
    intro c _ F hf hfe
    refine hq p g a (observe a b c) hi hsize G hG F hf fun x hx => ?_
    have hh := hv (x+c) (hfe x hx)
    have hh' : observe a b (x+c) = observe a (observe a b c) x := by
      funext i
      simp only [observe,Pi.add_apply,map_add,add_assoc]
    rwa [← hh']
  rw [Fintype.card_piFinset,Nat.cast_prod] at hb
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hT i)) (by positivity))

abbrev window := Grid.rect (fun _ : Fin 2 => 1)

theorem degree_window : Degree window 3 := by
  simpa using ArithmeticChart.rect_degree (Fin 2)

theorem net_sum {N : ℕ} (hn : 1 < N) (v : Fin 2 → Fin (N+1))
    (h : Strict window N (net 3 N v)) : net 3 N v 0 + net 3 N v 1 < 1 := by
  have hh := h (fun _ => 1) (Grid.mem_rect.mpr fun _ => le_rfl)
  rw [Fin.sum_univ_two,Nat.cast_one,one_mul,one_mul] at hh
  exact hh.trans_lt (sub_lt_self _ (by positivity))

theorem net_rational {N : ℕ} (v : Fin 2 → Fin (N+1)) (i : Fin 2) :
    ∃ q : ℚ, net 3 N v i = q := by
  refine ⟨(1-1/(N:ℚ))*((v i).val/(N:ℚ)) + 1/(2*(3:ℕ)*(N:ℚ)),?_⟩
  simp [net]

end BeyondBox.PlaneEstimate
