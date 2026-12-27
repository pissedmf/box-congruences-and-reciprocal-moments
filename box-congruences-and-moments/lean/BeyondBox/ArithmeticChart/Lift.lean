module

public import BeyondBox.ArithmeticChart.Presentation
public import BeyondBox.ArithmeticChart.Base
public import BeyondBox.Specialization.Transfer

/-!
# Unconditional arithmetic lift and prime replacement for finite charts
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Sparse BeyondBox.Specialization BeyondBox.Specialization.Chart
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {G : Chart K} [Fintype G.Param]

theorem image_slots {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) :
    (univ.image f).card ≤ Nat.card A := by
  rw [Nat.card_eq_fintype_card,← card_univ]
  exact card_image_le

omit [Fintype G.Param] [∀ i, Fintype (K i)] in
theorem slot_nat {p : ℕ} {s : ∀ i, Widths (D i)}
    {E : Finset (Digits D)} (hs : E ⊆ productGrid s) (a : Maps D K p)
    (hm : 1 + Fintype.card ι ≤ (productGrid s).card) :
    Nat.card (Slot s a E) ≤ (productGrid s).card^3 := by
  rw [Nat.card_eq_fintype_card,pow_succ' _ 2]
  exact (slot_card hs a).trans (Nat.mul_le_mul_right _ hm)

set_option maxHeartbeats 650000 in
omit [Fintype G.Param] in
theorem condition_count {p k : ℕ} {s : ∀ i, Widths (D i)} {a : Maps D K p}
    {E : Finset (Digits D)} (J : G.Selection s a E k) (hs : E ⊆ productGrid s)
    (hm : 1 + Fintype.card ι ≤ (productGrid s).card) :
    (conditions J).card ≤ (productGrid s).card^3 := by
  unfold conditions
  exact (image_slots (J.atSlot (universal G D))).trans (slot_nat hs a hm)

omit [DecidableEq ι] [Fintype G.Param] in
theorem selected_solution {F : Type*} [Field F] {p k : ℕ} {s : ∀ i, Widths (D i)} {a : Maps D K p}
    {E : Finset (Digits D)} (hE : G.Realizes F s a E k) :
    ∃ (J : G.Selection s a E k) (x : Vars G D → F),
      x ∈ locus (equations G E) F ∧ passes x (conditions J) := by
  obtain ⟨x,J,hx,hJ⟩ := selected hE
  refine ⟨J,read x,?_,?_⟩
  · rw [mem_locus,point_read]
    exact hx
  · intro f hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    rw [at_slot,point_read]
    exact (hJ j).ne_zero

/-- The order degree and exponent are independent of the level k.
There is no assumption on arithmetic projections or certificates. -/
theorem small_solution (G : Chart K) [Fintype G.Param] (D : ι → Type*)
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] :
    ∃ n e B : ℕ, 0 < n ∧ 0 < B ∧ ∀ k : ℕ, ∃ m : ℕ,
      ∀ (p : ℕ) (F : Type) [Field F] [CharP F p] (s : ∀ i, Widths (D i)),
      m < (productGrid s).card → (productGrid s).card ^ B < p →
      ∀ (a : Maps D K p) (E : Finset (Digits D)), E ⊆ productGrid s →
        G.Realizes F s a E k → G.Small s a E k n e := by
  obtain ⟨d,hd⟩ := eq_cost G D
  obtain ⟨n,b,B,hn,hB,h⟩ := uniform (Vars G D) d 3
  refine ⟨n,orderExp b n,B,hn,hB,?_⟩
  intro k
  obtain ⟨t,ht⟩ := slot_cost G D k
  obtain ⟨m,hm⟩ := h t
  let lower := 2 + m + n^2 + Fintype.card (Vars G D) + 1 + Fintype.card ι +
    orderExp b n + valueExp n b t * (1 + Fintype.card ι)
  refine ⟨lower,?_⟩
  intro p F _ _ s hM hP a E hs hE
  unfold lower at hM
  have h₂ : 2 ≤ (productGrid s).card := by omega
  obtain ⟨J,x,hx,hu⟩ := selected_solution hE
  have hc : ∀ P ∈ conditions J, Cost (productGrid s).card t P := by
    intro P hP
    obtain ⟨j,_,rfl⟩ := mem_image.mp hP
    exact ht s h₂ E hs p a J j
  obtain ⟨y,hy,he,hv⟩ := hm _ p F h₂ (by omega) hP _ _ (hd s h₂ E hs) hc
    (condition_count J hs (by omega)) x hx hu
  exact J.small hs (by omega) (presented J h₂ (by omega) (by omega) hy he hc hv)

theorem lift (G : Chart K) [Fintype G.Param] (D : ι → Type*)
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] :
    ∃ n e : ℕ, 0 < n ∧ G.Lift D n e := by
  obtain ⟨n,e,B,hn,hB,h⟩ := small_solution G D
  refine ⟨n,e,hn,?_⟩
  intro k
  obtain ⟨m,hm⟩ := h k
  refine ⟨m,B,Nat.cast_pos.mpr hB,?_⟩
  intro p hp s hM hP
  rw [volumeOf,Nat.cast_lt] at hM
  rw [Real.rpow_natCast,volumeOf,← Nat.cast_pow,Nat.cast_lt] at hP
  exact hm p (ZMod p) s hM hP

theorem replacement (G : Chart K) [Fintype G.Param] (D : ι → Type*)
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] {d : ℕ} (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ Replacement D G.family d A := by
  obtain ⟨n,e,hn,h⟩ := lift G D
  exact ⟨_,exponent_pos hn d e,Chart.replacement hd h⟩

theorem measured_grid {Λ : Finset (ι → ℕ)} {d : ℕ} {ε : ℝ}
    (hd : Degree Λ d) (hm : Decreasing G.family)
    (hg : PrimeInput D G.family Λ d) (he : 0 < ε) :
    ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧ GridEstimate D G.family Λ ε k A (fun _ _ => True) := by
  obtain ⟨n,e,hn,hl⟩ := lift G D
  exact Chart.comparison hd hm hg hn hl he

end BeyondBox.ArithmeticChart
