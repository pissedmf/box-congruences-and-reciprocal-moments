module

public import BeyondBox.MarkedComparison.Geometric
public import BeyondBox.MarkedComparison.Encoding
public import BeyondBox.MarkedComparison.Subbox

/-!
# Three adaptive cells distinguish any prescribed subinterval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

namespace Partition

/-- The middle code is occupied exactly on the chosen subinterval. -/
def region (l r x : ℕ) : Option Bool :=
  if x ≤ l then none else some (decide (x > r))

theorem region_middle {l r x : ℕ} : region l r x = some false ↔ x ∈ Ioc l r := by
  unfold region
  rw [mem_Ioc]
  split_ifs <;> simp <;> omega

def leftCut (a b l : ℕ) := max a (min b l)
def rightCut (a b l r : ℕ) := max (leftCut a b l) (min b r)

def leftEnd (a b l r : ℕ) : Option Bool → ℕ
  | none => a
  | some false => leftCut a b l
  | some true => rightCut a b l r

def rightEnd (a b l r : ℕ) : Option Bool → ℕ
  | none => leftCut a b l
  | some false => rightCut a b l r
  | some true => b

theorem end_order {a b : ℕ} (hab : a ≤ b) (l r : ℕ) (c : Option Bool) :
    leftEnd a b l r c ≤ rightEnd a b l r c := by
  rcases c with _ | (_ | _) <;> simp only [leftEnd,rightEnd,rightCut,leftCut] <;> omega

theorem region_mem {a b : ℕ} (_hab : a ≤ b) (l r x : ℕ) (c : Option Bool) :
    x ∈ Ioc a b ∧ region l r x = c ↔ leftEnd a b l r c < x ∧ x ≤ rightEnd a b l r c := by
  rcases c with _ | (_ | _) <;>
    simp only [mem_Ioc,region,leftEnd,rightEnd,rightCut,leftCut] <;>
    split_ifs <;> simp <;> omega

variable {κ : Type*} {J : κ → Finset ℕ} {i : κ} {a b : ℕ}

/-- In the application l and r read the retained modulus from the residual. -/
def threeCells (hJ : J i = Ioc a b) (hab : a ≤ b)
    (l r : (κ → ℕ) → ℕ) : Intervals J i (Option Bool) where
  cells := fun _ => univ
  lower := fun y => leftEnd a b (l y) (r y)
  upper := fun y => rightEnd a b (l y) (r y)
  id := fun y => region (l y) (r y)
  ordered := fun y c _ => end_order hab (l y) (r y) c
  partition := by
    intro y n c
    rw [hJ,region_mem hab]
    simp

theorem threeCells_card (hJ : J i = Ioc a b) (hab : a ≤ b)
    (l r : (κ → ℕ) → ℕ) (y : κ → ℕ) :
    ((threeCells hJ hab l r).cells y).card = 3 := by
  change (univ : Finset (Option Bool)).card = 3
  rw [card_univ,Fintype.card_option,Fintype.card_bool]

end Partition

end BeyondBox.MarkedComparison
