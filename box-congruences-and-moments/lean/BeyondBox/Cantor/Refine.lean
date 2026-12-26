module

public import BeyondBox.Cantor.Level

/-!
# Refining equal weights and keeping children inside their parents
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

namespace Level

variable (s : Level) (g : Batch d s.R)

def refine : Level where
  R := g.next
  size := s.size*g.count
  start i := left d (s.label g i)
  big := by linarith [g.grow,g.base]
  hp := Nat.mul_pos s.hp g.count_pos
  bounded i hi := by
    have hl := s.bounded _ (s.parent g hi)
    have hr := g.next_positive
    have ht : left d (s.label g i) ≤ left d (s.label g i)+1/g.next := by
      exact le_add_of_nonneg_right (by positivity)
    have h := g.nesting (s.valid g hi)
    exact ⟨hl.1.trans (h ⟨le_rfl,ht⟩).1,(h ⟨ht,le_rfl⟩).2.trans hl.2⟩
  separated i hi j hj hn _ hx _ hy := g.wide.trans_le (g.apart (s.valid g hi)
    (s.valid g hj) (fun e => hn (s.label_inj g (mem_range.mpr hi) (mem_range.mpr hj) e)) hx hy)

theorem sub (hi : i < (s.refine g).size) :
    (s.refine g).cell i ⊆ s.cell (i/g.count) :=
  g.nesting (s.valid g hi)

def slot (x : ℝ) := ⌊x*s.size⌋₊

theorem slot_lt (hx : x ∈ Set.Ico (0:ℝ) 1) : s.slot x < s.size := by
  have hs := s.hp
  exact (Nat.floor_lt (mul_nonneg hx.1 (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (by positivity) hx.2)

theorem coherent (hx : 0 ≤ x) :
    (s.refine g).slot x/g.count = s.slot x := by
  apply eq_of_forall_le_iff
  intro t
  unfold slot
  change t ≤ ⌊x*↑(s.size*g.count)⌋₊/g.count ↔ _
  rw [Nat.le_div_iff_mul_le g.count_pos,Nat.le_floor_iff (by positivity),
    Nat.le_floor_iff (by positivity),Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_iff_left₀ (by exact_mod_cast g.count_pos : (0:ℝ) < g.count)

def root : Level where
  R := 1
  size := 1
  start _ := 0
  big := le_rfl
  hp := by decide
  bounded _ _ := by norm_num
  separated i hi j hj h := by omega

end Level

end Cantor

end Correlation

end BeyondBox.Pairs
