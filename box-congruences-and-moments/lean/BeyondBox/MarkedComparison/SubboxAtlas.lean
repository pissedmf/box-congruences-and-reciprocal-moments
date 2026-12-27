module

public import BeyondBox.MarkedComparison.ThreeCells

/-!
# Faithful records with three cells adapted to a chosen subbox
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Partition

namespace Search

variable {κ ι : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {J : κ → Finset ℕ}

variable (S : Search κ) (L : Finset ℕ)
  (hk : Fintype.card (Option ι) = S.k) (hJ : ∀ i n, n ∈ J i → 0 < n)
  (iq : κ) (a b : κ → ℕ) (l r : ℕ → κ → ℕ)
  (hI : ∀ u : ↥S.tags, J (S.coord u.val.1) = Ioc (a (S.coord u.val.1)) (b (S.coord u.val.1)))
  (hab : ∀ u : ↥S.tags, a (S.coord u.val.1) ≤ b (S.coord u.val.1))

def subboxCuts (u : ↥S.tags) :
    Partition (S.labelsOf u hk) (Fintype.piFinset J) (Option Bool) :=
  fromBox (S.labelsOf u hk) hJ (threeCells (hI u) (hab u)
    (fun y => l (y iq) (S.coord u.val.1)) (fun y => r (y iq) (S.coord u.val.1)))

theorem subboxCuts_card (u : ↥S.tags) (y : κ → ℕ) :
    ((S.subboxCuts hk hJ iq a b l r hI hab u).cells y).card = 3 :=
  threeCells_card (hI u) (hab u)
    (fun z => l (z iq) (S.coord u.val.1)) (fun z => r (z iq) (S.coord u.val.1)) y

theorem subbox_refines :
    (S.canonical L hk (S.subboxCuts hk hJ iq a b l r hI hab)).refines iq
      (fun q i => Ioc (l q i) (r q i)) := by
  refine ⟨fun _ _ c => c = some false, ?_⟩
  intro u _ y hy c _ m hm hm'
  let i := S.coord u.val.1
  have hp := (S.labelsOf u hk).row_pos (positive_box hJ) hy
  have hu : 0 < y i := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem y (mem_univ _)) hp
  let P := l (y iq) i
  let Q := r (y iq) i
  change leftEnd (a i) (b i) P Q c / y i < m at hm
  change m ≤ rightEnd (a i) (b i) P Q c / y i at hm'
  have h := (region_mem (hab u) P Q (m * y i) c).mpr
    ⟨(Nat.div_lt_iff_lt_mul hu).mp hm,(Nat.le_div_iff_mul_le hu).mp hm'⟩
  change m * y i ∈ Ioc P Q ↔ c = some false
  rw [← h.2,region_middle]

theorem subbox_matched (fixed : ∀ u ∈ S.subsearch L, S.coord u.val.1 ≠ iq)
    {x x' : κ → ℕ} (h : (S.canonical L hk (S.subboxCuts hk hJ iq a b l r hI hab)).matched x x') :
    (∀ i, x i ∈ Ioc (l (x iq) i) (r (x iq) i)) ↔
      ∀ i, x' i ∈ Ioc (l (x' iq) i) (r (x' iq) i) :=
  Atlas.matched_subbox _ h fixed (S.subbox_refines L hk hJ iq a b l r hI hab)

end Search

end BeyondBox.MarkedComparison
