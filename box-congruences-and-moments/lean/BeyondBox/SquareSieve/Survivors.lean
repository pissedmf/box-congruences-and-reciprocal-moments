module

public import BeyondBox.SquareSieve.Admissible
public import BeyondBox.SquareSieve.Summation

/-!
# All admissible quadruples after the two sieve ranges
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open SquareTail

def prescribed (H κ : ℝ) : Finset ℕ :=
  (range (⌊8 * H ^ κ⌋₊ + 1)).filter (Qrange H κ)

theorem mem_prescribed {H κ : ℝ} {q : ℕ} (h : 0 < H) :
    q ∈ prescribed H κ ↔ Qrange H κ q := by
  simp only [prescribed, mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun hq => ⟨(Nat.le_floor_iff (by positivity)).mpr (hq.bounds h).2, hq⟩⟩

theorem PNT15.prescribed_size (pnt : PNT15) {κ : ℝ} (hk : 5 / 4 < κ) (hk' : κ < 25 / 16) :
    ∀ᶠ H : ℝ in atTop, H ^ κ / (64 ^ 3 * Real.log H ^ 3) ≤ (prescribed H κ).card := by
  filter_upwards [pnt.products hk hk', eventually_gt_atTop (0 : ℝ)] with H hp hH
  obtain ⟨Q, hQ, hu⟩ := hp
  refine hu.trans ?_
  exact_mod_cast card_le_card (show Q ⊆ prescribed H κ from
    fun q hq => (mem_prescribed hH).mpr (hQ q hq))

/-- All restrictions of the initial weighted count. -/
def Weighted (S : Samples) (w : Weight) (κ : ℝ) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∀ q, Qrange H κ q → ∀ x ∈ S H q,
    Raw H q x ∧ 0 ≤ w H x ∧ w H x ≤ 1

def preliminary (S : Samples) (P a : ℕ) (κ δ H : ℝ) : Finset Quad :=
  pack (prescribed H κ) (retained S P a H δ)

def largeBad (S : Samples) (P a : ℕ) (κ δ H : ℝ) : Finset Quad :=
  (preliminary S P a κ δ H).filter fun z =>
    ∃ p : ℕ, p.Prime ∧ H ^ δ < p ∧ extra p z.1 z.2

def survivors (S : Samples) (P a : ℕ) (κ δ H : ℝ) : Finset Quad :=
  preliminary S P a κ δ H \ largeBad S P a κ δ H

def Tail (S : Samples) (P a : ℕ) (κ δ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℝ in atTop,
    ((largeBad S P a κ δ H).card : ℝ) ≤ K * H ^ (5 - κ - η)

variable {S : Samples} {w : Weight} {P a : ℕ} {κ l c δ : ℝ}

theorem survives (hw : Weighted S w κ) (hk : 5 / 4 < κ) (P a : ℕ) (δ : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ z ∈ survivors S P a κ δ H, Point P a H κ z.1 z.2 := by
  filter_upwards [hw, separated hk, eventually_gt_atTop (1 : ℝ)] with H h0 h1 h2
  have hp := zero_lt_one.trans h2
  intro z hz
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hz
  obtain ⟨hq,hx⟩ := mem_pack.mp hu
  obtain ⟨hx', hfix, hs⟩ := mem_filter.mp hx
  have hr := (mem_prescribed hp).mp hq
  refine ⟨(h0 _ hr _ hx').1, h2, h1, hr, hfix, clean_of_fixed hfix ?_⟩
  intro p hpr hgt hex
  rcases le_or_gt (p : ℝ) (H ^ δ) with h | h
  · exact hs p ((mem_small hp).mpr ⟨h,hpr,hgt⟩) hex
  · exact hv (mem_filter.mpr ⟨hu,p,hpr,h,hex⟩)

theorem many_survivors (pnt : PNT15) (hw : Weighted S w κ)
    (hw' : ClassEstimate S w κ l c) (hc : 0 < c)
    (hk : 5 / 4 < κ) (hk' : κ < 25 / 16) (hP : 200 ≤ P)
    (hδ : 0 < δ) (hl : δ < l / 3) (hd : δ < (3 / 8) / 2)
    (ht : Tail S P a κ δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ H : ℝ in atTop,
      A * H ^ (5 - κ) / Real.log H ^ 3 ≤ (survivors S P a κ δ H).card := by
  let A := c / (4 * 64 ^ 4 * (P.factorial : ℝ) ^ 3)
  have hM := Nat.factorial_pos P
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A / 2, by positivity, remove_tail hA (preliminary S P a κ δ) (largeBad S P a κ δ) ?_ ht⟩
  filter_upwards [hw, hw'.uniform hc, pnt.prescribed_size hk hk', separated hk,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop P.factorial, eventually_gt_atTop (1 : ℝ)]
    with H hraw hU hQ hsep hm hH
  have hp := zero_lt_one.trans hH
  refine packed_count hH hc _ _ (fun q hq => (mem_prescribed hp).mp hq) hQ ?_
  intro q hq
  have hr := (mem_prescribed hp).mp hq
  exact retained_count a hP hc hH hδ hl hd hm hsep hU
    (fun x hx => (hraw q hr x hx).2) hr

end BeyondBox.SquareSieve
