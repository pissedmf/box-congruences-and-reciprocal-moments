module

public import BeyondBox.Cantor.Refine

/-!
# Nested cells and the real-valued map from a unit interval of addresses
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

structure Family where
  d : ℕ
  degree : 2 ≤ d

def unit := Set.Ico (0:ℝ) 1

namespace Family

variable (F : Family)

def batch (s : Level) : Batch F.d s.R := Classical.choice (batches F.degree s.big)

def level : ℕ → Level
  | 0 => Level.root
  | j+1 => (level j).refine (F.batch (level j))

def step (j : ℕ) := F.batch (F.level j)

theorem next (j : ℕ) : F.level (j+1) = (F.level j).refine (F.step j) := rfl

def origin (x : ℝ) (j : ℕ) := (F.level j).start ((F.level j).slot x)

def value (x : ℝ) : ℝ := sSup (Set.range (F.origin x))

theorem nested (hx : x ∈ unit) : Antitone fun j => (F.level j).cell ((F.level j).slot x) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [F.next]
  have hi := ((F.level j).refine (F.step j)).slot_lt hx
  exact ((F.level j).sub (F.step j) hi).trans (by
    rw [(F.level j).coherent (F.step j) hx.1])

theorem inside (hx : x ∈ unit) (j : ℕ) :
    F.value x ∈ (F.level j).cell ((F.level j).slot x) := by
  have hi (k) : F.origin x k ∈ (F.level k).cell ((F.level k).slot x) :=
    (F.level k).start_mem _
  have hu : ∀ k, F.origin x k ≤ F.origin x j+1/(F.level j).R := by
    intro k
    rcases le_total j k with h|h
    · exact (F.nested hx h (hi k)).2
    exact le_trans (F.nested hx h (hi j)).1 (hi j).2
  have ht : F.value x ≤ F.origin x j+1/(F.level j).R :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact hu k)
  have hb : BddAbove (Set.range (F.origin x)) :=
    ⟨_,by rintro _ ⟨k,rfl⟩; exact hu k⟩
  exact ⟨le_csSup hb (Set.mem_range_self j),ht⟩

theorem bounded (hx : x ∈ unit) : F.value x ∈ Set.Icc (0:ℝ) 1 := by
  have hi := (F.level 0).bounded _ ((F.level 0).slot_lt hx)
  exact ⟨hi.1.trans (F.inside hx 0).1,(F.inside hx 0).2.trans hi.2⟩

theorem rapid (j : ℕ) : 2*(F.level j).R ≤ (F.level (j+1)).R := (F.step j).grow

theorem increasing : StrictMono fun j => (F.level j).R :=
  strictMono_nat_of_lt_succ fun j => by
    change (F.level j).R < (F.level (j+1)).R
    linarith [F.rapid j,(F.level j).rp]

theorem large : Tendsto (fun j => (F.level j).R) atTop atTop := by
  refine tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro j
  induction j with
  | zero => simpa using (F.level 0).rp.le
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith [F.rapid j,(F.level j).big]

theorem prime_large : Tendsto (fun j => (F.step j).P) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
  refine tendsto_atTop_mono ?_ F.large
  intro j
  change _ ≤ ((F.step j).P:ℝ)
  linarith [(F.step j).largeR,(F.level j).big]

theorem recurrence (hx : x ∈ unit) : recurs F.d (F.value x) := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨j,hj⟩ := (F.prime_large.eventually (eventually_ge_atTop n)).exists
  have h := F.inside hx (j+1)
  have hv := (F.level (j+1)).slot_lt hx
  rw [F.next] at h hv
  have ht := (F.level j).valid (F.step j) hv
  have hs := (F.step j).valid _ ((F.step j).valid_label ht).1
  exact ⟨_,hj.trans hs.2.1.le,_,((F.step j).location ht h).1⟩

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
