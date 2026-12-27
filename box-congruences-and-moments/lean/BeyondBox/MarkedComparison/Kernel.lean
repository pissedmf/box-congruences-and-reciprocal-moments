module

public import BeyondBox.MarkedComparison.Rows

/-!
# Success records and residual reweighting
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Search.Labels

variable {ι κ γ : Type*} [Fintype ι] {S : Search κ} {t : Tag}
  {A : S.Labels t (Option ι)} {Ω : Finset (κ → ℕ)}

namespace Search.Labels

theorem exchange_divisor {G : Type*} [AddCommMonoid G] (A : S.Labels t (Option ι)) (Ω : Finset (κ → ℕ))
    (F : (κ → ℕ) → (Option ι → ℕ) → G) :
    ∑ x ∈ full (S := S) (t := t) Ω, ∑ p ∈ A.valid x,
      F (eraseAt (S := S) (t := t) x p) p =
    ∑ y ∈ A.rows Ω, ∑ p ∈ Fintype.piFinset A.bands with putAt (S := S) (t := t) y p ∈ Ω, F y p := by
  have e (x : κ → ℕ) : A.valid x =
      (Fintype.piFinset A.bands).filter (fun p => (∏ i, p i) ∣ x (S.coord t.1)) := by
    ext p
    rw [mem_filter]
    exact A.separated.mem_choices _
  simp only [e, sum_filter]
  rw [sum_comm, sum_comm (s := A.rows Ω)]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun x _ => eraseAt (S := S) (t := t) x p)
    (fun y _ => putAt (S := S) (t := t) y p) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hh,hd⟩ := mem_filter.mp hx
    have hv : p ∈ A.valid x := (A.separated.mem_choices _).mpr ⟨hp,hd⟩
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hh,mem_image_of_mem _ hv⟩, ?_⟩
    rw [A.restore_valid hv]
    exact (mem_filter.mp hh).1
  · intro y hy
    obtain ⟨hh,hd⟩ := mem_filter.mp hy
    have hc := (chosen_iff (A := A) hp y).mpr (A.gate_of_row hh)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hc⟩,
      ((A.separated.mem_choices _).mp (A.valid_put hp y)).2⟩
  · intro x hx
    exact A.restore_valid ((A.separated.mem_choices _).mpr ⟨hp,(mem_filter.mp hx).2⟩)
  · exact fun y _ => A.remove_valid hp y
  · exact fun _ _ => rfl

end Search.Labels

namespace Partition

variable (C : Partition A Ω γ)

theorem split_cells {G : Type*} [AddCommMonoid G] {y : κ → ℕ} (hy : y ∈ A.rows Ω)
    (F : (Option ι → ℕ) → γ → G) :
    ∑ p ∈ Fintype.piFinset A.bands with putAt (S := S) (t := t) y p ∈ Ω,
      F p (C.identify y (∏ i, p i)) =
    ∑ c ∈ C.cells y, ∑ p ∈ cell (Fintype.piFinset A.bands) (C.lo y c) (C.hi y c), F p c := by
  simp only [cell, sum_filter]
  rw [sum_comm (s := C.cells y)]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : putAt (S := S) (t := t) y p ∈ Ω
  · have hi := (C.exactCell y hy p hp _).mp ⟨h,rfl⟩
    rw [ite_eq_left h, sum_eq_single_of_mem _ hi.1]
    · rw [ite_eq_left hi.2]
    · intro c hc hn
      exact ite_eq_right fun ht => hn ((C.exactCell y hy p hp c).mpr ⟨hc,ht⟩).2.symm
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun c hc => ite_eq_right fun ht =>
      h ((C.exactCell y hy p hp c).mpr ⟨hc,ht⟩).1).symm

end Partition

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

open Search.Labels

variable {ι κ γ β : Type*} [Fintype ι] {S : Search κ} {t : Tag}
  {A : S.Labels t (Option ι)} {Ω : Finset (κ → ℕ)}

namespace Partition

variable (C : Partition A Ω γ) (R : (κ → ℕ) → γ → β)

/-- The record is a deterministic function of the residual row and the interval label. -/
def record (x : κ → ℕ) (p : Option ι → ℕ) : β :=
  let y := eraseAt (S := S) (t := t) x p
  R y (C.identify y (∏ i, p i))

def draw (W : (κ → ℕ) → (Option ι → ℕ) → ℝ) (x : κ → ℕ) (b : β) : ℝ :=
  if S.chosen x t then
    ∑ p ∈ A.valid x, if C.record R x p = b then W x p else 0
  else 0

def exactK := C.draw R (fun x _ => uniformChoice A.bands (x (S.coord t.1)))

def reducedK := C.draw R (fun x p => rho A.bands (x (S.coord t.1) / (∏ i, p i)))

theorem draw_sum [Fintype β] (W : (κ → ℕ) → (Option ι → ℕ) → ℝ) (x : κ → ℕ) :
    ∑ b, C.draw R W x b = if S.chosen x t then ∑ p ∈ A.valid x, W x p else 0 := by
  by_cases h : S.chosen x t
  · simp only [draw, ite_eq_left h]
    rw [sum_comm]
    simp
  · simp [draw,h]

theorem exact_sum [Fintype β] (x : κ → ℕ) :
    ∑ b, C.exactK R x b = if S.chosen x t then 1 else 0 := by
  rw [exactK, draw_sum]
  split_ifs with h
  · exact uniformChoice_total (A.all_hits h)
  · rfl

theorem reduced_nonneg (x : κ → ℕ) (b : β) : 0 ≤ C.reducedK R x b := by
  unfold reducedK draw
  split
  · exact sum_nonneg fun _ _ => ite_nonneg (rho_mem _ _).1 le_rfl
  · exact le_rfl

theorem reduced_le (x : κ → ℕ) (b : β) : C.reducedK R x b ≤ C.exactK R x b := by
  unfold reducedK exactK draw
  split
  · refine sum_le_sum fun p hp => ?_
    split
    · exact A.separated.rho_choice_le hp
    · exact le_rfl
  · exact le_rfl

theorem exact_nonneg (x : κ → ℕ) (b : β) : 0 ≤ C.exactK R x b :=
  (C.reduced_nonneg R x b).trans (C.reduced_le R x b)

theorem reduced_eq [Fintype κ] {x : κ → ℕ} {w : ℕ}
    (hw : ∀ i q, q ∈ A.bands i → w < q)
    (hn : ¬repeated w (∏ i, x i)) (b : β) :
    C.reducedK R x b = C.exactK R x b := by
  have hu : ¬repeated w (x (S.coord t.1)) := by
    rintro ⟨q,hq,hp,hd⟩
    exact hn ⟨q,hq,hp,hd.trans (dvd_prod_of_mem x (mem_univ _))⟩
  unfold reducedK exactK draw
  split
  · refine sum_congr rfl fun p hp => ?_
    simp only [A.separated.rho_choice_eq hp hw hu]
  · rfl

end Partition

end BeyondBox.MarkedComparison
