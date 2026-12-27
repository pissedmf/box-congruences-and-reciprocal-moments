module

public import BeyondBox.PlaneEstimate.Segments

/-!
# Determinant-normalized projections admit a bounded proper cover
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.PlaneEstimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {p : ℕ} [Fact p.Prime] {h : Widths ι} {t : ℝ}

def cap (n : ℕ) : ℝ := Cut.geometric n * (Cut.geometric n * Cut.threshold n n)

def pieces (n : ℕ) : ℕ := ⌈2 * cap n⌉₊ + 1

theorem pieces_pos (n : ℕ) : 0 < pieces n := Nat.succ_pos _

theorem pieces_bound (n : ℕ) : 2 * cap n ≤ pieces n := by
  unfold pieces
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

theorem phi_bound (a : (ι → ℤ) →+ (Unit → ZMod p)) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : ∀ U, IsZLattice ℝ (h.lattice U) →
      let n := Fintype.card ι
      h.score U a t ≤ Cut.geometric n * Cut.threshold n n) :
    phi h.grid a t ≤ cap (Fintype.card ι) := by
  obtain ⟨U,hU,hu⟩ := h.phi_le a 0 ht ht'
  rw [phi_translate] at hu
  have hm : Module.finrank ℝ U ≤ Fintype.card ι := by
    simpa [Space] using Submodule.finrank_le U
  exact hu.trans (mul_le_mul (Cut.geometric_bounds hm).2 (hd U hU)
    (h.score_pos U a t).le (zero_le_one.trans (Cut.one_le_geometric _)))

theorem size_bound (a : (ι → ℤ) →+ (Unit → ZMod p)) :
    (h.grid.card : ℝ) ≤ phi h.grid a t * (p:ℝ)^t := by
  have hc : Lattice.charge (⊤ : AddSubgroup (Unit → ZMod p)) t = (p:ℝ)^t := by
    rw [Lattice.charge,AddSubgroup.card_top,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_unit,pow_one,ZMod.card]
  have hs : slice h.grid a ⊤ 0 = h.grid := by simp [slice]
  have hu := slice_le h.grid a t ⊤ 0
  rw [hs,hc] at hu
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans (prime_one p)) t)).mp hu

def cost (ι : Type*) [Fintype ι] : ℝ := (pieces (Fintype.card ι) : ℝ)^Fintype.card ι

theorem proper_cover (a : (ι → ℤ) →+ (Unit → ZMod p)) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : ∀ U, IsZLattice ℝ (h.lattice U) →
      let n := Fintype.card ι
      h.score U a t ≤ Cut.geometric n * Cut.threshold n n) :
    ∃ (g : Widths ι) (C : Finset (ι → ℤ)), Covers h.grid g.grid C ∧ (C.card : ℝ) ≤ cost ι ∧
      Set.InjOn a g.grid ∧ (g.grid.card : ℝ) ≤ (p:ℝ)^t := by
  let n := Fintype.card ι
  let q := pieces n
  have hq : 0 < q := pieces_pos n
  obtain ⟨C,hC,hl⟩ := cut_cover h hq
  have hu := phi_bound a ht ht' hd
  have hq' : 2*phi h.grid a t ≤ q := (mul_le_mul_of_nonneg_left hu (by norm_num)).trans
    (pieces_bound _)
  refine ⟨_,C,hC,?_,proper_cut a t hq (by linarith [phi_nonneg h.grid a t]),?_⟩
  · unfold cost
    exact_mod_cast hl
  rcases cut_size h hq with h₁|h₂
  · rw [h₁,Nat.cast_one]
    exact Real.one_le_rpow (prime_one p).le ht
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by exact_mod_cast hq)
  have hv : (q:ℝ) * ((cut h q hq).grid.card:ℝ) ≤ 2*h.grid.card := by exact_mod_cast h₂
  exact hv.trans ((mul_le_mul_of_nonneg_left (size_bound (h := h) (t := t) a) (by norm_num)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hq' (by positivity)))

end BeyondBox.PlaneEstimate
