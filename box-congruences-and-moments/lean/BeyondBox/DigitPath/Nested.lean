module

public import BeyondBox.DigitPath.Cell

/-!
# Nested cells and disjoint siblings
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


variable {A : Law} {v : Node} {p : Frame} {x y : ℝ} {i j : ℕ}

theorem chart_substitution (h : Sound p) (hj : 1 ≤ j) (hx : 0 ≤ x) :
    chart (p.advance j) x = chart p (1 / ((j:ℝ)+x)) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hv : 0 < (j:ℝ)+x := by positivity
  have h₁ := (h.advance hj).bottom hx
  have h₂ := h.bottom (x:=1 / ((j:ℝ)+x)) (by positivity)
  unfold chart
  rw [div_eq_div_iff h₁.ne' h₂.ne']
  simp only [Frame.advance]
  push_cast
  field_simp
  ring

theorem child_parameter (hj : 1 ≤ j) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    1 / ((j:ℝ)+x) ∈ Set.Ioo (0:ℝ) 1 := by
  have hv : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hw : 1 < (j:ℝ)+x := by linarith [hx.1]
  exact ⟨one_div_pos.mpr (by linarith),(div_lt_iff₀ (by linarith : 0 < (j:ℝ)+x)).mpr (by linarith)⟩

theorem closed_nested (h : Sound p) (hj : 1 ≤ j) :
    closedCell (p.advance j) ⊆ closedCell p := by
  rintro _ ⟨x,hx,rfl⟩
  have hv : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hw : 1 ≤ (j:ℝ)+x := by linarith [hx.1]
  exact ⟨_,⟨(one_div_pos.mpr (by linarith : 0 < (j:ℝ)+x)).le,(div_le_iff₀ (by linarith : 0 < (j:ℝ)+x)).mpr (by linarith)⟩,
    (chart_substitution h hj hx.1).symm⟩

theorem nested (h : Sound p) (hj : 1 ≤ j) :
    cell (p.advance j) ⊆ cell p := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,child_parameter hj hx,(chart_substitution h hj hx.1.le).symm⟩

theorem siblings (h : Sound p) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    Disjoint (cell (p.advance i)) (cell (p.advance j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  rw [chart_substitution h hj hy.1.le,chart_substitution h hi hx.1.le] at he
  have ht := h.injective (Set.Ioo_subset_Icc_self (child_parameter hj hy))
    (Set.Ioo_subset_Icc_self (child_parameter hi hx)) he
  simp only [one_div,inv_inj] at ht
  rcases lt_or_gt_of_ne hij with hij|hij
  · have hn : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith [hx.2,hy.1]
  have hn : (j:ℝ)+1 ≤ i := by exact_mod_cast hij
  linarith [hx.1,hy.2]

theorem kid_cells_disjoint (h : A.Legal v) :
    (↑(A.kids v) : Set ℕ).PairwiseDisjoint (fun j => cell (A.child v j).p) :=
  fun _ hi _ hj hij => siblings h.sound (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hij

/-- The limit of an infinite simple continued fraction, evaluated from its cylinders. -/
def value (f : ℕ → ℕ) : ℝ :=
  let S := ⋂ n, closedCell (cf f n)
  if h : S.Nonempty then h.choose else 0

variable {f : ℕ → ℕ}

theorem Law.Valid.inside (hf : A.Valid f) (n : ℕ) : value f ∈ closedCell (cf f n) := by
  have he : (⋂ n, closedCell (cf f n)).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun i => closed_nested (cf_sound hf i) (mem_Icc.mp (hf i)).1) (fun i => ?_)
      (cf_sound hf 0).closed_compact (fun i => (cf_sound hf i).closed_compact.isClosed)
    exact ⟨_,0,Set.left_mem_Icc.mpr zero_le_one,rfl⟩
  simp only [value,dite_eq_left he]
  exact Set.mem_iInter.mp he.choose_spec n

theorem Law.Valid.approx (hf : A.Valid f) (n : ℕ) :
    |value f - (rat f n:ℝ)| ≤ 1 / ((rat f n).den:ℝ)^2 := by
  rw [rat,(cf_sound hf n).reduced.2]
  exact (cf_sound hf n).distance (hf.inside n)
    ⟨0,Set.left_mem_Icc.mpr zero_le_one,chart_zero (cf f n)⟩

end BeyondBox.DigitPath
