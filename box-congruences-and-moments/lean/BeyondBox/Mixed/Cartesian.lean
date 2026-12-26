module

public import BeyondBox.Mixed.Window

/-!
# Unequal side lengths and arbitrary sparse full-rank products

An empty row support contributes weight zero. The comparison cost
is uniform over the row patterns once the number of rows and
columns has been fixed.
-/

@[expose] public section

noncomputable section

open Finset Matrix BoxMoments
open scoped Classical

namespace BeyondBox.Mixed

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  {p k : ℕ} [Fact p.Prime] {M : Matrix σ ι (ZMod p)} {b : σ → ZMod p}
  {t : ZMod p} {B : ℝ} {θ : ι → ℝ}

def maximum (M : Matrix σ ι (ZMod p)) (θ : ι → ℝ) (i : σ) :=
  let s := univ.filter (fun j => M i j ≠ 0)
  (insert 0 (s.image θ)).sup' (insert_nonempty _ _) id

omit [Fintype σ] [DecidableEq ι] in
theorem maxima (M : Matrix σ ι (ZMod p)) (θ : ι → ℝ) : Rows M θ (maximum M θ) := by
  constructor
  · exact fun _ => le_sup' id (mem_insert_self _ _)
  exact fun _ j hj => le_sup' id (mem_insert_of_mem
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ j,hj⟩)))

theorem cartesian (h : Full M) (ht : t ≠ 0) (S : ι → Finset (ZMod p))
    (hs : ∀ i, (S i).Nonempty)
    (hc : Sparse.Comparison p (fun i => lifts (S i)) (window M) k B)
    (hθ : ∀ i, 0 ≤ θ i) (hw : ∑ i, maximum M θ i ≤ 1)
    (E : Finset (ι → ZMod p)) (he : E ⊆ box S)
    (hx : ∀ x ∈ E, (∏ i, (b i + (M *ᵥ x) i)) = t) :
    (E.card : ℝ) ≤ B * ∏ i, max 1 ((S i).card / (p : ℝ)^θ i) := by
  let F := [equation M b t]
  have hF : ∀ Q ∈ F, BoxMoments.Grid.Supported (window M) Q := by
    simp only [F,List.mem_singleton,forall_eq]
    exact supported _ _
  have hh (x) (h' : x ∈ E) : Curves.Root F x := by
    simp [Curves.Root,F,evaluation,hx x h']
  have hr (x) : Curves.Rigid F k x := fun u hu =>
    rigid h ht _ _ (hu.2.2 _ (List.mem_singleton.mpr rfl))
  have hsub : E.image Curves.liftPoint ⊆ box (fun i => lifts (S i)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_box.mpr fun i => mem_image_of_mem _ (mem_box.mp (he hx) i)
  have hl := hc θ (admissible hθ (maxima _ _) hw) (Path.system F) _ hsub (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Curves.good hF (hh _ hx) (hr _))
  rw [card_image_of_injective _ Curves.lift_injective] at hl
  refine hl.trans_eq (congrArg (B * ·) (prod_congr rfl fun i _ => ?_))
  rw [prime_phi (A := lifts (S i)) _ ((hs i).image _) (lifts_inj _),card_lifts]

end BeyondBox.Mixed
