module

public import BeyondBox.MarkedComparison.Search
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import BeyondBox.MarkedComparison.Full

/-!
# Finite faithful records for any set of search lists
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {κ ι : Type*} [Fintype ι]

namespace Search

variable (S : Search κ)

/-- Every tag in the search has exactly k slots. -/
def labelsOf (t : ↥S.tags) (h : Fintype.card ι = S.k) : S.Labels t.val ι := by
  let e : ι ≃ ↥t.val.2 := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe, ((S.mem_tags t.val).mp t.property).2.2,h])
  exact ⟨(S.mem_tags t.val).mp t.property, fun i => (e i).val,
    fun _ _ he => e.injective (Subtype.ext he), fun i => (e i).property,
    fun j hj => ⟨e.symm ⟨j,hj⟩, by simp⟩⟩

theorem tag_count {J : ℕ} (hJ : ∀ l ∈ S.lists, (S.indices l).card ≤ J) :
    S.tags.card ≤ S.lists.card * J ^ S.k := by
  unfold tags
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun l hl => card_image_le.trans ?_
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hJ l hl) _)

end Search

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι κ γ : Type*} [Fintype ι] {S : Search κ} {Ω : Finset (κ → ℕ)}

namespace Search

variable (S : Search κ) (L : Finset ℕ)

def subsearch := (univ : Finset ↥S.tags).filter (fun t => t.val.1 ∈ L)

theorem subsearch_iff (t : Tag) (ht : t ∈ S.tags) :
    (∃ u ∈ S.subsearch L, u.val = t) ↔ t.1 ∈ L := by
  constructor
  · rintro ⟨u, hu,rfl⟩
    exact (mem_filter.mp hu).2
  · exact fun h => ⟨⟨t,ht⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

variable (hk : Fintype.card (Option ι) = S.k)
  (C : ∀ u : ↥S.tags, Partition (S.labelsOf u hk) Ω γ)

def recordSpace : Finset (Tag × (κ → ℕ) × γ) :=
  (S.subsearch L).biUnion fun u =>
    ((S.labelsOf u hk).rows Ω).biUnion fun y =>
      ((C u).cells y).image fun c => (u.val,y,c)

theorem record_mem {u : ↥S.tags} (hu : u ∈ S.subsearch L)
    {y : κ → ℕ} (hy : y ∈ (S.labelsOf u hk).rows Ω)
    {c : γ} (hc : c ∈ (C u).cells y) :
    (u.val,y,c) ∈ S.recordSpace L hk C :=
  mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ hc⟩⟩

/-- The extra None symbol gives a total encoding function on impossible data. -/
def canonical : Atlas S Ω ι γ (Option ↥(S.recordSpace L hk C)) ↥S.tags where
  index := S.subsearch L
  tag := Subtype.val
  inj := fun _ _ _ _ h => Subtype.ext h
  label := fun u => S.labelsOf u hk
  cut := C
  encode := fun u y c =>
    if h : (u.val,y,c) ∈ S.recordSpace L hk C then some ⟨_,h⟩ else none

theorem canonical_faithful : (S.canonical L hk C).faithful := by
  intro u hu y hy c hc v hv z hz d hd he
  have h1 := S.record_mem L hk C hu hy hc
  have h2 := S.record_mem L hk C hv hz hd
  simp only [canonical, h1, h2, ↓reduceDIte, Option.some.injEq] at he
  have h := congrArg Subtype.val he
  simp only [Prod.mk.injEq] at h
  exact ⟨Subtype.ext h.1,h.2⟩

theorem canonical_success (x : κ → ℕ) :
    (S.canonical L hk C).success x ↔ ∃ l ∈ L, first S.lists (S.pass x) l :=
  (S.canonical L hk C).success_iff x (S.subsearch_iff L)

end Search

end BeyondBox.MarkedComparison
