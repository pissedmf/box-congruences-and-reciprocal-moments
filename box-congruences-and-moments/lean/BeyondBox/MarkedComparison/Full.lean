module

public import BeyondBox.MarkedComparison.Atlas
public import BeyondBox.MarkedComparison.Coupling

/-!
# Matching the complete observation, including failure flags
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Search.Labels

variable {ι κ γ β τ : Type*} [Fintype ι] {S : Search κ} {Ω : Finset (κ → ℕ)}

namespace Atlas

variable (A : Atlas S Ω ι γ β τ)

/-- A faithful encoding reveals the tag, residual tuple and interval label. -/
def faithful : Prop :=
  ∀ u ∈ A.index, ∀ y ∈ (A.label u).rows Ω, ∀ c ∈ (A.cut u).cells y,
    ∀ v ∈ A.index, ∀ z ∈ (A.label v).rows Ω, ∀ d ∈ (A.cut v).cells z,
      A.encode u y c = A.encode v z d → u = v ∧ y = z ∧ c = d

def represents (x : κ → ℕ) (u : τ) (y : κ → ℕ) (c : γ) :=
  ∃ p ∈ cell (Fintype.piFinset (A.label u).bands) ((A.cut u).lo y c) ((A.cut u).hi y c),
    x = restore (S.coord (A.tag u).1) y (∏ i, p i)

def matched (x x' : κ → ℕ) :=
  x = x' ∨ ∃ u ∈ A.index, ∃ y ∈ (A.label u).rows Ω, ∃ c ∈ (A.cut u).cells y,
    A.represents x u y c ∧ A.represents x' u y c

theorem support {x : κ → ℕ} (hx : x ∈ Ω) {b : β} (h : 0 < A.K x b) :
    ∃ u ∈ A.index, ∃ y ∈ (A.label u).rows Ω, ∃ c ∈ (A.cut u).cells y,
      A.encode u y c = b ∧ A.represents x u y c := by
  obtain ⟨u,hu,he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  unfold Partition.exactK Partition.draw at he
  split_ifs at he with hc
  · obtain ⟨p,hp,hR⟩ := exists_ne_zero_of_sum_ne_zero he
    split_ifs at hR with hr
    · let y := eraseAt (S := S) (t := A.tag u) x p
      let c := (A.cut u).identify y (∏ i, p i)
      have hy : y ∈ (A.label u).rows Ω :=
        mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,hc⟩,mem_image_of_mem _ hp⟩
      have ha := (((A.label u).separated.mem_choices _).mp hp).1
      have hv := (A.label u).restore_valid hp
      have hs := ((A.cut u).exactCell y hy p ha c).mp
        ⟨by unfold y; rw [hv]; exact hx, rfl⟩
      exact ⟨u,hu,y,hy,c,hs.1,hr,p,mem_filter.mpr ⟨ha,hs.2⟩,hv.symm⟩
    · exact (hR rfl).elim
  · exact (he rfl).elim

theorem match_success (hA : A.faithful) {x x' : κ → ℕ}
    (hx : x ∈ Ω) (hx' : x' ∈ Ω) {b : β} (h : 0 < A.K x b) (h' : 0 < A.K x' b) :
    A.matched x x' := by
  obtain ⟨u,hu,y,hy,c,hc,hb,hr⟩ := A.support hx h
  obtain ⟨v,hv,z,hz,d,hd,hb',hr'⟩ := A.support hx' h'
  obtain ⟨rfl,rfl,rfl⟩ := hA u hu y hy c hc v hv z hz d hd (hb.trans hb'.symm)
  exact Or.inr ⟨u,hu,y,hy,c,hc,hr,hr'⟩

theorem same_coordinate {x x' : κ → ℕ} {i : κ} (h : A.matched x x')
    (hi : ∀ u ∈ A.index, i ≠ S.coord (A.tag u).1) : x i = x' i := by
  rcases h with rfl | ⟨u,hu,y,_,c,_,⟨p,_,rfl⟩,⟨q,_,rfl⟩⟩
  · rfl
  · simp [restore, hi u hu]

end Atlas

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι] [Fintype β]
  {S : Search κ} {Ω : Finset (κ → ℕ)}

namespace Atlas

variable (A : Atlas S Ω ι γ β τ)

/-- Every exceptional atom is retained exactly. -/
def fullK (x : ↥Ω) : β ⊕ ↥Ω → ℝ
  | .inl b => A.K x.val b
  | .inr y => if ¬A.success x.val ∧ x = y then 1 else 0

omit [Fintype β] in
theorem full_nonneg (x : ↥Ω) (b : β ⊕ ↥Ω) : 0 ≤ A.fullK x b := by
  cases b with
  | inl b => exact A.nonneg x.val b
  | inr y => simp only [fullK]; split <;> norm_num

theorem full_sum (x : ↥Ω) : ∑ b, A.fullK x b = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [fullK, A.row]
  by_cases h : A.success x.val
  · simp [h]
  · simp [h]

omit [Fintype β] in
theorem full_matched (hA : A.faithful) (x y : ↥Ω) (b : β ⊕ ↥Ω)
    (hx : 0 < A.fullK x b) (hy : 0 < A.fullK y b) : A.matched x.val y.val := by
  cases b with
  | inl b => exact A.match_success hA x.property y.property hx hy
  | inr z =>
    simp only [fullK] at hx hy
    split_ifs at hx hy with h h' <;> try exact (lt_irrefl (0:ℝ) (by assumption)).elim
    exact Or.inl (congrArg Subtype.val (h.2.trans h'.2.symm))

/-- The record TV controls the probability of losing the common residual,
list of marked bands or partition cell in an explicit tuple coupling. -/
theorem tuple_coupling (hA : A.faithful) {μ ν : ↥Ω → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ' : ∑ a, μ a = 1) (hν' : ∑ a, ν a = 1) :
    ∃ J : ↥Ω → ↥Ω → ℝ,
      (∀ x y, 0 ≤ J x y) ∧ (∀ x, ∑ y, J x y = μ x) ∧ (∀ y, ∑ x, J x y = ν y) ∧
      ∑ x, ∑ y, (if A.matched x.val y.val then 0 else J x y) ≤
        1/2 * ∑ b, |∑ x, (μ x - ν x) * A.fullK x b| := by
  refine ⟨coupling μ ν A.fullK, fun x y =>
      (joint_nonneg hμ hν A.full_nonneg x y).trans
        (joint_le_coupling hμ hν hμ' A.full_nonneg A.full_sum x y),
    coupling_rows hμ hν hμ' hν' A.full_nonneg A.full_sum, ?_, ?_⟩
  · intro y
    simp_rw [coupling_comm μ ν]
    exact coupling_rows hν hμ hν' hμ' A.full_nonneg A.full_sum y
  · exact coupling_failure (R := fun x y => A.matched x.val y.val)
      hμ hν hμ' hν' A.full_nonneg A.full_sum (A.full_matched hA)

end Atlas

end BeyondBox.MarkedComparison
