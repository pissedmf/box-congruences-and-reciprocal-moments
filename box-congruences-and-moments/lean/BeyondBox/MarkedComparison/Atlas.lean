module

public import BeyondBox.MarkedComparison.Kernel

/-!
# Combining the successful searches and their record laws
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Search.Labels

private def permitted {ι κ : Type*} [Fintype ι] {S : Search κ} {t : Tag}
    (A : S.Labels t (Option ι)) (Ω : Finset (κ → ℕ)) (y : κ → ℕ) :=
  (Fintype.piFinset A.bands).filter fun p => putAt (S := S) (t := t) y p ∈ Ω

variable {ι κ γ β : Type*} [Fintype ι] [Fintype κ] {S : Search κ} {t : Tag}
  {A : S.Labels t (Option ι)} {Ω : Finset (κ → ℕ)}

namespace Partition

variable (C : Partition A Ω γ) (R : (κ → ℕ) → γ → β)

private theorem reduced_reindex (D : ℕ → ℝ) (b : β) :
    ∑ x ∈ Ω, D (∏ i, x i) * C.reducedK R x b =
      ∑ y ∈ A.rows Ω, ∑ p ∈ permitted A Ω y,
        if R y (C.identify y (∏ i, p i)) = b then
          D ((∏ i, p i) * ∏ i, y i) * rho A.bands (y (S.coord t.1)) else 0 := by
  let F (y : κ → ℕ) (p : Option ι → ℕ) :=
    if R y (C.identify y (∏ i, p i)) = b then
      D ((∏ i, p i) * ∏ i, y i) * rho A.bands (y (S.coord t.1)) else 0
  refine Eq.trans ?_ (A.exchange_divisor Ω F)
  rw [full, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold reducedK draw
  split_ifs with hx
  · rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have he : (∏ i, p i) * ∏ i, eraseAt (S := S) (t := t) x p i = ∏ i, x i := by
      rw [← prod_restore (S.coord t.1)]
      exact congrArg (fun u : κ → ℕ => ∏ i, u i) (A.restore_valid hp)
    simp only [F, record, he]
    simp only [eraseAt, remove_self]
    split_ifs with ht <;> simp at * <;> intro h <;> contradiction
  · rw [mul_zero]

theorem reduced_formula (D : ℕ → ℝ) (b : β) :
    ∑ x ∈ Ω, D (∏ i, x i) * C.reducedK R x b =
      ∑ y ∈ A.rows Ω, ∑ c ∈ C.cells y, if R y c = b then
        rho A.bands (y (S.coord t.1)) *
          ∑ p ∈ cell (Fintype.piFinset A.bands) (C.lo y c) (C.hi y c),
            D ((∏ i, p i) * ∏ i, y i) else 0 := by
  rw [C.reduced_reindex R]
  refine sum_congr rfl fun y hy => ?_
  let F (p : Option ι → ℕ) (c : γ) :=
    if R y c = b then D ((∏ i, p i) * ∏ i, y i) * rho A.bands (y (S.coord t.1)) else 0
  refine Eq.trans (C.split_cells hy F) ?_
  refine sum_congr rfl fun c _ => ?_
  by_cases h : R y c = b
  · simp only [F, ite_eq_left h, ← sum_mul]
    rw [mul_comm]
  · simp [F,h]

theorem reduced_comparison [Fintype β] (D : ℕ → ℝ) (hΩ : ∀ x ∈ Ω, 0 < ∏ i, x i) :
    ∑ b, |∑ x ∈ Ω, D (∏ i, x i) * C.reducedK R x b| ≤ (C.chart hΩ).discrepancy D := by
  let M (y : κ → ℕ) (c : γ) :=
    ∑ p ∈ cell (Fintype.piFinset A.bands) (C.lo y c) (C.hi y c), D ((∏ i, p i) * ∏ i, y i)
  let G (y : κ → ℕ) (c : γ) (b : β) :=
    if R y c = b then rho A.bands (y (S.coord t.1)) * M y c else 0
  calc
    _ ≤ ∑ b, ∑ y ∈ A.rows Ω, ∑ c ∈ C.cells y, |G y c b| := by
      refine sum_le_sum fun b _ => ?_
      rw [C.reduced_formula R]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun c _ => ?_
      change _ ≤ |M y c|
      simp only [G, apply_ite abs, abs_zero, sum_ite_eq, mem_univ, ite_true, abs_mul]
      rw [abs_of_nonneg (rho_mem _ _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (rho_mem _ _).2

end Partition

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι] {S : Search κ} {Ω : Finset (κ → ℕ)}

/-- Any subcollection of tags can be used, in particular only reserve tags
in a search which first exhausts every primary list. -/
structure Atlas (S : Search κ) (Ω : Finset (κ → ℕ)) (ι γ β τ : Type*) [Fintype ι] where
  index : Finset τ
  tag : τ → Tag
  inj : Set.InjOn tag index
  label : ∀ u, S.Labels (tag u) (Option ι)
  cut : ∀ u, Partition (label u) Ω γ
  encode : τ → (κ → ℕ) → γ → β

namespace Atlas

variable (A : Atlas S Ω ι γ β τ)

def K (x : κ → ℕ) (b : β) := ∑ u ∈ A.index, (A.cut u).exactK (A.encode u) x b
def reduced (x : κ → ℕ) (b : β) := ∑ u ∈ A.index, (A.cut u).reducedK (A.encode u) x b
def success (x : κ → ℕ) := ∃ u ∈ A.index, S.chosen x (A.tag u)

theorem reduced_nonneg (x : κ → ℕ) (b : β) : 0 ≤ A.reduced x b :=
  sum_nonneg fun _ _ => Partition.reduced_nonneg _ _ _ _

theorem reduced_le (x : κ → ℕ) (b : β) : A.reduced x b ≤ A.K x b :=
  sum_le_sum fun _ _ => Partition.reduced_le _ _ _ _

theorem nonneg (x : κ → ℕ) (b : β) : 0 ≤ A.K x b :=
  (A.reduced_nonneg x b).trans (A.reduced_le x b)

theorem row [Fintype β] (x : κ → ℕ) :
    ∑ b, A.K x b = if A.success x then 1 else 0 := by
  unfold K
  rw [sum_comm]
  simp only [Partition.exact_sum]
  split_ifs with h
  · obtain ⟨u, hu, he⟩ := h
    rw [sum_eq_single_of_mem u hu]
    · exact ite_eq_left he
    · exact fun v hv hne => ite_eq_right fun e => hne (A.inj hv hu (Search.chosen_unique e he))
  · exact sum_eq_zero fun u hu => ite_eq_right fun e => h ⟨u,hu,e⟩

theorem success_iff (x : κ → ℕ) {L : Finset ℕ}
    (h : ∀ t ∈ S.tags, (∃ u ∈ A.index, A.tag u = t) ↔ t.1 ∈ L) :
    A.success x ↔ ∃ l ∈ L, first S.lists (S.pass x) l := by
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨(A.tag u).1,(h _ ((S.mem_tags _).mpr (Search.chosen_good he))).mp ⟨u,hu,rfl⟩,
      Search.chosen_first he⟩
  · rintro ⟨l,hl,hf⟩
    obtain ⟨t,ht,hc⟩ := Search.chosen_exists (S := S) (x := x) ⟨l,hf.1,hf.2.1⟩
    have he := first_unique (Search.chosen_first hc) hf
    obtain ⟨u,hu,rfl⟩ := (h t ht).mpr (he.symm ▸ hl)
    exact ⟨u,hu,hc⟩

theorem row_le [Fintype β] (x : κ → ℕ) : ∑ b, A.K x b ≤ 1 := by
  rw [A.row]
  split <;> norm_num

variable [Fintype κ]

def above (w : ℕ) := ∀ u ∈ A.index, ∀ i q, q ∈ (A.label u).bands i → w < q

theorem reduced_eq {x : κ → ℕ} {w : ℕ} (hw : A.above w)
    (hx : ¬repeated w (∏ i, x i)) (b : β) :
    A.reduced x b = A.K x b :=
  sum_congr rfl fun u hu => (A.cut u).reduced_eq _ (hw u hu) hx b

theorem reduced_comparison [Fintype β] (D : ℕ → ℝ) (hΩ : ∀ x ∈ Ω, 0 < ∏ i, x i) :
    ∑ b, |∑ x ∈ Ω, D (∏ i, x i) * A.reduced x b| ≤
      ∑ u ∈ A.index, ((A.cut u).chart hΩ).discrepancy D := by
  calc
    _ ≤ ∑ b, ∑ u ∈ A.index,
        |∑ x ∈ Ω, D (∏ i, x i) * (A.cut u).reducedK (A.encode u) x b| := by
      refine sum_le_sum fun b _ => ?_
      simp only [reduced, mul_sum]
      rw [sum_comm]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun u _ => (A.cut u).reduced_comparison (A.encode u) D hΩ

end Atlas

end BeyondBox.MarkedComparison
