module

public import BeyondBox.ArithmeticChart.Cost
public import BeyondBox.ArithmeticChart.Coordinates
public import BoxMoments.Modulus.Bounds

/-!
# Bounds on every equation and every separating test
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.Sparse BeyondBox.Specialization BeyondBox.Specialization.Chart
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {ι : Type*} {D K : ι → Type*}
  {G : Chart K} {A B : Type*} [CommRing A] [CommRing B]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {p k : ℕ} {s : ∀ i, Widths (D i)} {a : Maps D K p} {E : Finset (Digits D)}

theorem digit_bound {i : ι} {v : D i → ℤ} (h : v ∈ (s i).grid) (d : D i) :
    (v d).natAbs ≤ (productGrid s).card := by
  have hp := part_le s i
  rw [Widths.grid_sites,BoxMoments.sites_card,← BoxMoments.boxSize_cast,volumeOf] at hp
  apply le_trans _ ((BoxMoments.side_le_size (s i).pos d).trans (Nat.cast_le.mp hp))
  have hv := ((s i).mem_grid _).mp h d
  omega

def rowCost (D : ι → Type*) [∀ i, Fintype (D i)] :=
  2 + univ.sup fun i => Fintype.card (D i)

set_option maxHeartbeats 500000 in
theorem row_cost (G : Chart K) (i : ι) {v : D i → ℤ} (hv : v ∈ (s i).grid) (j : K i) :
    Cost (productGrid s).card (rowCost D) ((universal G D).u i v j) := by
  let M := (productGrid s).card
  change Cost M (rowCost D) (∑ d : D i, (v d : Form (Vars G D)) *
    X (.inr (.inr ⟨i,d,j⟩) : Vars G D))
  refine (Cost.sum (d := 2) _ _ ?_).mono ?_
  · intro d _
    have h : (v d).natAbs ≤ M^1 := by rw [pow_one]; exact digit_bound hv d
    rw [← map_intCast (C : ℤ →+* Form (Vars G D)) (v d), Int.cast_id]
    exact (Cost.const h).var _
  · rw [card_univ]
    exact Nat.add_le_add_left (le_sup (f := fun i => Fintype.card (D i)) (mem_univ i)) 2

def substitution (G : Chart K) (v : Digits D) :
    G.Param ⊕ Sigma K → Form (Vars G D) :=
  Sum.elim (universal G D).c
    (fun j => value (universal G D).u (universal G D).b v j.1 j.2)

theorem substitution_cost (G : Chart K) {v : Digits D} (hv : v ∈ productGrid s)
    (j : G.Param ⊕ Sigma K) :
    Cost (productGrid s).card (rowCost D + 1) (substitution G v j) := by
  have hm : 1 ≤ rowCost D := by unfold rowCost; omega
  rcases j with c|⟨i,j⟩
  · exact (Cost.variable_cost (.inl c : Vars G D)).mono (by omega)
  · exact (row_cost G i (Fintype.mem_piFinset.mp hv i) j).add
      ((Cost.variable_cost (.inr (.inl ⟨i,j⟩) : Vars G D)).mono hm)

theorem site_cost (G : Chart K) (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (T : Finset (Form (G.Param ⊕ Sigma K))) :
    ∃ d : ℕ, ∀ s : ∀ i, Widths (D i), 2 ≤ (productGrid s).card →
      ∀ v ∈ productGrid s, ∀ f ∈ T, Cost (productGrid s).card d ((universal G D).atSite v f) := by
  choose e he using fun f : T => subst_cost (Vars G D) (rowCost D + 1) f.val
  refine ⟨univ.sup e,fun s hm v hv f hf => ?_⟩
  have h := he ⟨f,hf⟩ _ hm (substitution G v) (substitution_cost G hv)
  have hC := RingHom.ext_int (Int.castRingHom (Form (Vars G D))) C
  rw [Point.atSite,Chart.atPoint,hC]
  exact h.mono (le_sup (f := e) (mem_univ _))

theorem eq_cost (G : Chart K) (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] :
    ∃ d : ℕ, ∀ s : ∀ i, Widths (D i), 2 ≤ (productGrid s).card →
      ∀ E ⊆ productGrid s, ∀ f ∈ equations G E, Cost (productGrid s).card d f := by
  obtain ⟨d,h⟩ := site_cost G D G.eqs
  refine ⟨d,fun s hm E hs f hf => ?_⟩
  obtain ⟨⟨v,g⟩,hz,rfl⟩ := mem_image.mp hf
  exact h s hm v (hs (mem_product.mp hz).1) g (mem_product.mp hz).2

theorem slot_cost (G : Chart K) (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (k : ℕ) :
    ∃ d : ℕ, ∀ s : ∀ i, Widths (D i), 2 ≤ (productGrid s).card →
      ∀ E ⊆ productGrid s, ∀ (p : ℕ) (a : Maps D K p) (J : G.Selection s a E k)
        (j : Slot s a E), Cost (productGrid s).card d (J.atSlot (universal G D) j) := by
  obtain ⟨d,h⟩ := site_cost G D (G.tests k)
  refine ⟨max d (rowCost D + 1),fun s hm E hs p a J j => ?_⟩
  rcases j with v|⟨i,z⟩
  · exact (h s hm v (hs v.property) _ (J.test v).property).mono (le_max_left _ _)
  · exact ((row_cost G i z.val.1.property (J.coord i z)).sub
      (row_cost G i z.val.2.property (J.coord i z))).mono (le_max_right _ _)

end BeyondBox.ArithmeticChart
