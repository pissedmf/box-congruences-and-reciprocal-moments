module

public import BeyondBox.Grids.Nesting

/-!
# Choosing a constant number of children in each parent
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

structure Level where
  R : ℝ
  size : ℕ
  start : ℕ → ℝ
  big : 1 ≤ R
  hp : 0 < size
  bounded : ∀ i < size, 0 ≤ start i ∧ start i+1/R ≤ 1
  separated : ∀ i < size, ∀ j < size, i ≠ j →
    ∀ x ∈ Set.Icc (start i) (start i+1/R),
    ∀ y ∈ Set.Icc (start j) (start j+1/R), 1/R < |x-y|

def pick (S : Finset Label) (i : ℕ) :=
  if h : i < S.card then (S.equivFin.symm ⟨i,h⟩).val else (0,0)

theorem picked {S : Finset Label} (hi : i < S.card) : pick S i ∈ S := by
  rw [pick,dite_eq_left hi]
  exact Subtype.property _

theorem pick_inj {S : Finset Label} (hi : i < S.card) (hj : j < S.card)
    (he : pick S i = pick S j) : i = j := by
  rw [pick,pick,dite_eq_left hi,dite_eq_left hj] at he
  exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))

namespace Level

variable (s : Level) (g : Batch d s.R)

def cell (i : ℕ) := Set.Icc (s.start i) (s.start i+1/s.R)

theorem rp : 0 < s.R := zero_lt_one.trans_le s.big

theorem start_mem (i : ℕ) : s.start i ∈ s.cell i :=
  ⟨le_rfl,le_add_of_nonneg_right (one_div_nonneg.mpr s.rp.le)⟩

def label (i : ℕ) : Label :=
  pick (g.choices (s.start (i/g.count))) (i%g.count)

theorem parent (hi : i < s.size*g.count) : i/g.count < s.size :=
  (Nat.div_lt_iff_lt_mul g.count_pos).mpr hi

theorem index (hi : i < s.size*g.count) :
    i%g.count < (g.choices (s.start (i/g.count))).card := by
  have ht := s.bounded _ (s.parent g hi)
  exact (Nat.mod_lt _ g.count_pos).trans_le (g.enough ht.1 ht.2)

theorem valid (hi : i < s.size*g.count) :
    s.label g i ∈ g.choices (s.start (i/g.count)) :=
  picked (s.index g hi)

theorem label_inj : Set.InjOn (s.label g) (range (s.size*g.count)) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hv : i/g.count = j/g.count := by
    by_contra hn
    have h₁ := (g.valid_label (s.valid g hi')).2.2.2.1
    rw [he] at h₁
    have h₂ := (g.valid_label (s.valid g hj')).2.2.2.1
    have hr := s.rp
    have ht : 3/(4*s.R) ≤ 1/s.R := by field_simp; norm_num
    have hg : 0 < 1/(4*s.R) := by positivity
    have hs := s.separated _ (s.parent g hi') _ (s.parent g hj') hn
      (center d (s.label g j)) ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
      (center d (s.label g j)) ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
    rw [sub_self,abs_zero] at hs
    exact hs.not_ge (by positivity)
  have h₁ := s.index g hi'
  unfold label at he
  rw [hv] at he h₁
  have hu := pick_inj h₁ (s.index g hj') he
  exact (Nat.div_add_mod i g.count).symm.trans (by rw [hv,hu,Nat.div_add_mod])

end Level

end Cantor

end Correlation

end BeyondBox.Pairs
