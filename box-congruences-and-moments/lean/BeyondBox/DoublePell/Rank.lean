module

public import BeyondBox.DoublePell.Boxes

/-!
# The actual first N levels of the infinite rectangular spectrum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {α a b x y : ℝ} {M N : ℕ} {s t : Finset ℝ}

/-- An initial segment includes every positive-quadrant level below its members. -/
structure Initial (α : ℝ) (N : ℕ) (s : Finset ℝ) : Prop where
  card : s.card = N
  level : ∀ {x : ℝ}, x ∈ s → IsLevel α x
  down : ∀ {x y : ℝ}, x ∈ s → IsLevel α y → y ≤ x → y ∈ s

private theorem truncate (t : Finset ℝ) (h : N ≤ t.card) :
    ∃ s : Finset ℝ, s ⊆ t ∧ s.card = N ∧
      ∀ {x y : ℝ}, x ∈ s → y ∈ t → y ≤ x → y ∈ s := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases h.eq_or_lt with he | hl
    · exact ⟨t,Subset.rfl,he.symm,fun _ hy _ => hy⟩
    have ht := card_pos.mp (Nat.zero_le N |>.trans_lt hl)
    have hm := max'_mem t ht
    obtain ⟨s,hs,hc,hd⟩ := ih (t.erase (t.max' ht)) (erase_ssubset hm)
      (by rw [card_erase_of_mem hm]; omega)
    refine ⟨s, hs.trans (erase_subset _ _), hc, ?_⟩
    intro x y hx hy hxy
    refine hd hx (mem_erase.mpr ⟨?_,hy⟩) hxy
    obtain ⟨hne,hxt⟩ := mem_erase.mp (hs hx)
    exact (hxy.trans_lt (lt_of_le_of_ne (le_max' _ _ hxt) hne)).ne

theorem initial_exists (hα : 0 < α) (hi : Irrational α) (N : ℕ) :
    ∃ s, Initial α N s := by
  obtain ⟨L,_,hL⟩ := exists_enlargement hα α
  let t := (box α ⌊L * N⌋₊).filter (· ≤ (α+1) * (N : ℝ) ^ 2)
  have ht : ∀ {x}, IsLevel α x → x ≤ (α+1) * (N : ℝ)^2 → x ∈ t := by
    rintro _ ⟨m,n,hm,hn,rfl⟩ hx
    obtain ⟨hm',hn'⟩ := hL le_rfl (Nat.cast_nonneg N) hx
    exact mem_filter.mpr ⟨mem_box.mpr
      ⟨m,n,hm,hn,Nat.le_floor hm',Nat.le_floor hn',rfl⟩,hx⟩
  have hsub : box α N ⊆ t := by
    intro x hx
    apply ht _ (box_level_le hα le_rfl hx)
    obtain ⟨m,n,hm,hn,_,_,he⟩ := mem_box.mp hx
    exact ⟨m,n,hm,hn,he⟩
  have hcard := card_le_card hsub
  rw [card_box hi] at hcard
  obtain ⟨s,hs,hc,hd⟩ := truncate t ((show N ≤ N ^ 2 by nlinarith).trans hcard)
  refine ⟨s,hc,?_,?_⟩
  · intro x hx
    obtain ⟨m,n,hm,hn,_,_,he⟩ := mem_box.mp (mem_filter.mp (hs hx)).1
    exact ⟨m,n,hm,hn,he⟩
  · intro x y hx hy hxy
    exact hd hx (ht hy (hxy.trans (mem_filter.mp (hs hx)).2)) hxy

/-- The first `N` energies, with the empty fallback outside the intended domain. -/
def first (α : ℝ) (N : ℕ) : Finset ℝ :=
  if h : ∃ s, Initial α N s then h.choose else ∅

theorem first_spec (hα : 0 < α) (hi : Irrational α) (N : ℕ) :
    Initial α N (first α N) := by
  have h := initial_exists hα hi N
  rw [first, dite_eq_left h]
  exact h.choose_spec

theorem Initial.unique (hs : Initial α N s) (ht : Initial α N t) : s = t := by
  apply eq_of_subset_of_card_le _ (by rw [hs.card, ht.card])
  intro x hx
  by_contra hxt
  have hsub : t ⊆ s := by
    intro y hy
    exact hs.down hx (ht.level hy) (le_of_not_ge (fun h => hxt (ht.down hy (hs.level hx) h)))
  exact hxt ((eq_of_subset_of_card_le hsub (by rw [hs.card, ht.card])) ▸ hx)

theorem Initial.mem_of_cover (hs : Initial α N s) (hx : IsLevel α x)
    (hc : t.card ≤ N) (ht : ∀ {y}, IsLevel α y → y ≤ x → y ∈ t) : x ∈ s := by
  by_contra h
  have hsub : s ⊆ t := by
    intro y hy
    exact ht (hs.level hy) (le_of_not_ge (fun hxy => h (hs.down hy hx hxy)))
  have he := eq_of_subset_of_card_le hsub (hs.card.symm ▸ hc)
  exact h (he.symm ▸ ht hx le_rfl)

theorem Initial.height (hs : Initial α N s) (hα : 0 < α) (hi : Irrational α)
    (hb : α ≤ b) (hM : N ≤ M ^ 2) (hx : x ∈ s) : x ≤ (b+1) * (M : ℝ)^2 := by
  by_contra! h
  have hsub : box α M ⊆ s := by
    intro y hy
    apply hs.down hx _ ((box_level_le hα hb hy).trans h.le)
    obtain ⟨m,n,hm,hn,_,_,he⟩ := mem_box.mp hy
    exact ⟨m,n,hm,hn,he⟩
  have he := eq_of_subset_of_card_le hsub (by rw [hs.card, card_box hi]; exact hM)
  exact h.not_ge (box_level_le hα hb (he.symm ▸ hx))

end BeyondBox.DoublePell
