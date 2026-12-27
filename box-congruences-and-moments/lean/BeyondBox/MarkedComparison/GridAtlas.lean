module

public import BeyondBox.MarkedComparison.Grid
public import BeyondBox.MarkedComparison.Encoding

/-!
# The coupling observation at any fixed relative resolution
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

namespace Search

open Partition

variable {κ ι : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {J : κ → Finset ℕ}

variable (S : Search κ) (L : Finset ℕ)
  (hk : Fintype.card (Option ι) = S.k) (hJ : ∀ i n, n ∈ J i → 0 < n)
  (a b : κ → ℕ) (M : κ → ℝ) (ε : ℝ)
  (hI : ∀ u : ↥S.tags, J (S.coord u.val.1) = Ioc (a (S.coord u.val.1)) (b (S.coord u.val.1)))

def gridCuts (u : ↥S.tags) :
    Partition (S.labelsOf u hk) (Fintype.piFinset J) ℕ :=
  fromBox (S.labelsOf u hk) hJ (grid (hI u) (M (S.coord u.val.1)) ε)

theorem gridCuts_card (hp : ∀ i, 0 < M i) (he : 0 < ε) (hb : ∀ i, (b i:ℝ) ≤ 2 * M i)
    (u : ↥S.tags) (y : κ → ℕ) :
    (((S.gridCuts hk hJ a b M ε hI u).cells y).card:ℝ) ≤ 2/ε+1 :=
  grid_card (hI u) (hp _) he (hb _) y

theorem grid_narrow (hp : ∀ i, 0 < M i) (he : 0 ≤ ε) (ha : ∀ i, M i ≤ (a i:ℝ)+1) :
    (S.canonical L hk (S.gridCuts hk hJ a b M ε hI)).narrow ε := by
  intro u _ y hy c hc
  exact fromBox_narrow _ hJ (grid (hI u) (M (S.coord u.val.1)) ε) he
    (fun z d _ => Partition.grid_narrow (hI u) (hp _).le he (ha _) z d) y hy c hc

theorem grid_match (hp : ∀ i, 0 < M i) (he : 0 ≤ ε) (ha : ∀ i, M i ≤ (a i:ℝ)+1)
    {x x' : κ → ℕ}
    (h : (S.canonical L hk (S.gridCuts hk hJ a b M ε hI)).matched x x')
    (hx' : x' ∈ Fintype.piFinset J) (i : κ) :
    |(x i:ℝ)/x' i - 1| ≤ ε :=
  Atlas.matched_ratio _ h he (S.grid_narrow L hk hJ a b M ε hI hp he ha) i
    (hJ i _ (Fintype.mem_piFinset.mp hx' i))

end Search

end BeyondBox.MarkedComparison
