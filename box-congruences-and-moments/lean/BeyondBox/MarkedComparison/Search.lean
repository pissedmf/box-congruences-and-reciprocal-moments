module

public import Mathlib.Data.Finset.Powerset
public import BeyondBox.MarkedComparison.Delete
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

/-!
# Lexicographic marked search and reserve gates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- The first k elements of V, specified without a choice of enumeration. -/
structure Initial (k : ℕ) (V T : Finset ℕ) : Prop where
  sub : T ⊆ V
  card : T.card = k
  lower : ∀ i ∈ T, ∀ j ∈ V, j < i → j ∈ T

theorem Initial.unique {k : ℕ} {V T U : Finset ℕ}
    (h : Initial k V T) (h' : Initial k V U) : T = U := by
  apply eq_of_subset_of_card_le _ (by rw [h.card, h'.card])
  intro i hi
  by_contra hn
  have hs : U ⊆ T := by
    intro j hj
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exact h.lower i hi j (h'.sub hj) hlt
    · exact (hn hj).elim
    · exact (hn (h'.lower j hj i (h.sub hi) hgt)).elim
  have he := eq_of_subset_of_card_le hs (by rw [h.card, h'.card])
  exact hn (he.symm ▸ hi)

theorem initial_exists (k : ℕ) (V : Finset ℕ) (hk : k ≤ V.card) : ∃ T, Initial k V T := by
  induction k generalizing V with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    have hv : V.Nonempty := card_pos.mp (by omega)
    let m := V.min' hv
    have hm : m ∈ V := min'_mem V hv
    obtain ⟨U,hU⟩ := ih (V.erase m) (by rw [card_erase_of_mem hm]; omega)
    have hn : m ∉ U := fun e => (mem_erase.mp (hU.sub e)).1 rfl
    refine ⟨insert m U, insert_subset hm (hU.sub.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn,hU.card], ?_⟩
    intro i hi j hj hji
    rcases mem_insert.mp hi with rfl | hi
    · exact (hji.not_ge (min'_le _ _ hj)).elim
    · by_cases e : j = m
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert.mpr (Or.inr (hU.lower i hi j (mem_erase.mpr ⟨e,hj⟩) hji))

def occupied (J : Finset ℕ) (B : ℕ → Finset ℕ) (n : ℕ) :=
  J.filter fun i => (hits (B i) n).Nonempty

/-- The selected set T in one list, after ruling out preceding lists. -/
def wins (J : Finset ℕ) (B : ℕ → Finset ℕ) (k n : ℕ) (T : Finset ℕ) :=
  Initial k (occupied J B n) T

def earlierEmpty (J : Finset ℕ) (B : ℕ → Finset ℕ) (T : Finset ℕ) (u : ℕ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ J, j < i → j ∉ T → ¬(hits (B j) u).Nonempty

theorem wins_iff {J T : Finset ℕ} {B : ℕ → Finset ℕ} {k n : ℕ}
    (hT : T ⊆ J) (hk : T.card = k) :
    wins J B k n T ↔ (∀ i ∈ T, (hits (B i) n).Nonempty) ∧ earlierEmpty J B T n := by
  constructor
  · intro h
    exact ⟨fun _ hi => (mem_filter.mp (h.sub hi)).2, fun i hi j hj hlt hn hh =>
      hn (h.lower i hi j (mem_filter.mpr ⟨hj,hh⟩) hlt)⟩
  · rintro ⟨ho,he⟩
    exact ⟨fun i hi => mem_filter.mpr ⟨hT hi,ho i hi⟩, hk, fun i hi j hj hlt => by
      by_contra hn
      exact he i hi j (mem_filter.mp hj).1 hlt hn (mem_filter.mp hj).2⟩

def first (L : Finset ℕ) (passes : ℕ → Prop) (l : ℕ) : Prop :=
  l ∈ L ∧ passes l ∧ ∀ m ∈ L, m < l → ¬passes m

theorem first_unique {L : Finset ℕ} {passes : ℕ → Prop} {l m : ℕ}
    (h : first L passes l) (h' : first L passes m) : l = m :=
  le_antisymm (le_of_not_gt (fun e => h.2.2 m h'.1 e h'.2.1))
    (le_of_not_gt (fun e => h'.2.2 l h.1 e h.2.1))

theorem first_exists {L : Finset ℕ} {passes : ℕ → Prop}
    (h : ∃ l ∈ L, passes l) : ∃ l, first L passes l := by
  let V := L.filter passes
  have hv : V.Nonempty := by obtain ⟨l,hl,hp⟩ := h; exact ⟨l,mem_filter.mpr ⟨hl,hp⟩⟩
  have hm := mem_filter.mp (V.min'_mem hv)
  exact ⟨V.min' hv, hm.1, hm.2, fun m hm' hlt hp =>
    hlt.not_ge (min'_le _ _ (mem_filter.mpr ⟨hm',hp⟩))⟩

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {κ ι : Type*}

abbrev Tag := ℕ × Finset ℕ

/-- The finite ordered lists can include the primary lists followed by
the reserve lists. Disjointness is required only within one coordinate. -/
structure Search (κ : Type*) where
  k : ℕ
  lists : Finset ℕ
  coord : ℕ → κ
  indices : ℕ → Finset ℕ
  band : ℕ → ℕ → Finset ℕ
  prime : ∀ l ∈ lists, ∀ j ∈ indices l, ∀ p ∈ band l j, p.Prime
  disjoint : ∀ l ∈ lists, ∀ j ∈ indices l, ∀ r ∈ lists, ∀ t ∈ indices r,
    coord l = coord r → (l ≠ r ∨ j ≠ t) → Disjoint (band l j) (band r t)

namespace Search

variable (S : Search κ)

def pass (x : κ → ℕ) (l : ℕ) :=
  S.k ≤ (occupied (S.indices l) (S.band l) (x (S.coord l))).card

def prior (x : κ → ℕ) (l : ℕ) : Prop := ∀ m ∈ S.lists, m < l → ¬S.pass x m

def chosen (x : κ → ℕ) (t : Tag) :=
  t.1 ∈ S.lists ∧ S.prior x t.1 ∧
    wins (S.indices t.1) (S.band t.1) S.k (x (S.coord t.1)) t.2

def good (t : Tag) := t.1 ∈ S.lists ∧ t.2 ⊆ S.indices t.1 ∧ t.2.card = S.k

def gate (y : κ → ℕ) (t : Tag) :=
  S.prior y t.1 ∧ earlierEmpty (S.indices t.1) (S.band t.1) t.2 (y (S.coord t.1))

def tags : Finset Tag :=
  S.lists.biUnion fun l => ((S.indices l).powersetCard S.k).image (fun T => (l,T))

theorem mem_tags (t : Tag) : t ∈ S.tags ↔ S.good t := by
  rcases t with ⟨l,T⟩
  simp [tags, good, mem_powersetCard]

variable {S} {x : κ → ℕ} {t u : Tag}

theorem chosen_good (h : S.chosen x t) : S.good t :=
  ⟨h.1, fun _ hj => (mem_filter.mp (h.2.2.sub hj)).1, h.2.2.card⟩

theorem chosen_first (h : S.chosen x t) : first S.lists (S.pass x) t.1 :=
  ⟨h.1, (h.2.2.card.symm.le.trans (card_le_card h.2.2.sub)), h.2.1⟩

theorem chosen_unique (h : S.chosen x t) (h' : S.chosen x u) : t = u := by
  obtain ⟨l,T⟩ := t
  obtain ⟨m,U⟩ := u
  have e : l = m := first_unique (chosen_first h) (chosen_first h')
  subst m
  exact Prod.ext rfl (Initial.unique h.2.2 h'.2.2)

theorem chosen_exists (h : ∃ l ∈ S.lists, S.pass x l) : ∃ t ∈ S.tags, S.chosen x t := by
  obtain ⟨l, hl, hp, hf⟩ := first_exists h
  obtain ⟨T,hT⟩ := initial_exists S.k _ hp
  have ht : S.chosen x (l,T) := ⟨hl,hf,hT⟩
  exact ⟨(l,T), (S.mem_tags _).mpr (chosen_good ht),ht⟩

/-- An indexing of the selected bands by the prime slots of a chart. -/
structure Labels (S : Search κ) (t : Tag) (ι : Type*) where
  good : S.good t
  index : ι → ℕ
  inj : Function.Injective index
  mem : ∀ i, index i ∈ t.2
  onto : ∀ j ∈ t.2, ∃ i, index i = j

namespace Labels

variable (A : S.Labels t ι)

def bands (i : ι) := S.band t.1 (A.index i)

theorem index_mem (i : ι) : A.index i ∈ S.indices t.1 := A.good.2.1 (A.mem i)

theorem separated : Separated A.bands := by
  exact ⟨fun i => S.prime _ A.good.1 _ (A.index_mem i),
    fun i j h => S.disjoint _ A.good.1 _ (A.index_mem i) _ A.good.1 _ (A.index_mem j)
      rfl (Or.inr (fun e => h (A.inj e)))⟩

theorem all_hits (h : S.chosen x t) (i : ι) :
    (hits (A.bands i) (x (S.coord t.1))).Nonempty :=
  (mem_filter.mp (h.2.2.sub (A.mem i))).2

theorem previous_disjoint {l j : ℕ} (hl : l ∈ S.lists) (hj : j ∈ S.indices l)
    (he : S.coord l = S.coord t.1) (hne : l ≠ t.1 ∨ j ∉ t.2) (i : ι) :
    Disjoint (S.band l j) (A.bands i) :=
  S.disjoint l hl j hj _ A.good.1 _ (A.index_mem i) he
    (hne.imp_right fun e h => e (h ▸ A.mem i))

end Labels

end Search

end BeyondBox.MarkedComparison
