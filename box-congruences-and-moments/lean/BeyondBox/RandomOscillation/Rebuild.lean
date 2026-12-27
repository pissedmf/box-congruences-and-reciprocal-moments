module

public import BeyondBox.RandomOscillation.Triangular
public import BeyondBox.RandomOscillation.Mixing
public import BeyondBox.ProductDensity.Paths

/-!
# Reindexing the iid multipliers and rebuilding the full path
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped ProbabilityTheory

variable {l : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Position within the full path, with both indices starting at zero. -/
def slot (j : ℕ) (i : Fin (l+1)) : ℕ := i.val + (l+1)*j

@[simp] lemma slot_div (j : ℕ) (i : Fin (l+1)) : slot j i / (l+1) = j := by
  rw [slot, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt i.isLt, zero_add]

@[simp] lemma slot_mod (j : ℕ) (i : Fin (l+1)) : slot j i % (l+1) = i.val := by
  rw [slot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

lemma slot_injective :
    Function.Injective (fun p : ℕ × Fin (l+1) => slot p.1 p.2) := by
  intro p q h
  exact Prod.ext (by simpa using congrArg (fun k => k / (l+1)) h)
    (Fin.ext (by simpa using congrArg (fun k => k % (l+1)) h))

def pack (l : ℕ) (Y : ℕ → ℝ) (j : ℕ) (i : Fin (l+1)) := Y (slot j i)

lemma measurable_pack (l : ℕ) : Measurable (pack l) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

def inside (v : Fin l → ℝ) (i : Fin (l+1)) : ℝ := Fin.cases 1 v i

def rebuild (y : ℕ → ℝ) (w : ℕ → Fin l → ℝ) (k : ℕ) :=
  path y (k/(l+1)) * inside (w (k/(l+1))) ⟨k%(l+1), Nat.mod_lt _ (Nat.succ_pos l)⟩

lemma measurable_rebuild : Measurable (Function.uncurry (rebuild (l := l))) := by
  have hi (i : Fin (l+1)) : Measurable fun w => inside w i := by
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ i => exact measurable_pi_apply i
  apply Measurable.of_eval
  intro k
  have hp : Measurable fun y => path y (k/(l+1)) :=
    (measurable_pi_apply _).comp measurable_path
  exact (hp.comp measurable_fst).mul
    ((hi _).comp ((measurable_pi_apply _).comp measurable_snd))

lemma rebuild_slot (y : ℕ → ℝ) (w : ℕ → Fin l → ℝ) (j : ℕ) (i : Fin (l+1)) :
    rebuild y w (slot j i) = path y j * inside (w j) i := by
  simp [rebuild]

lemma packed_prefix (Y : ℕ → ℝ) (j n : ℕ) (hn : n ≤ l+1) :
    path (extend (pack l Y j)) n = ∏ i ∈ range n, Y ((l+1)*j+i) := by
  refine prod_congr rfl fun i hi => ?_
  have h := (mem_range.mp hi).trans_le hn
  simp only [extend, dite_eq_left h, pack, slot, add_comm i]

lemma packed_path (Y : ℕ → ℝ) (l j : ℕ) :
    path (fun k => (block (pack l Y k)).1) j = path Y ((l+1)*j) := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    unfold path at ih ⊢
    rw [prod_range_succ, ih, block_fst, packed_prefix _ _ _ le_rfl, Nat.mul_succ,
      prod_range_add Y ((l+1)*j) (l+1)]

lemma rebuild_packed (Y : ℕ → ℝ) (l : ℕ) :
    rebuild (fun j => (block (pack l Y j)).1) (fun j => (block (pack l Y j)).2) = path Y := by
  funext k
  obtain ⟨j,i,rfl⟩ : ∃ j, ∃ i : Fin (l+1), k = slot j i :=
    ⟨k/(l+1), ⟨k%(l+1), Nat.mod_lt _ (Nat.succ_pos _)⟩, (Nat.mod_add_div _ _).symm⟩
  rw [rebuild_slot, packed_path]
  cases i using Fin.cases with
  | zero => simp [inside, slot]
  | succ i =>
    simp only [inside, Fin.cases_succ, block_snd, packed_prefix _ _ _ (Nat.succ_le_succ i.isLt.le)]
    unfold path slot
    rw [add_comm i.succ.val ((l+1)*j), prod_range_add Y ((l+1)*j) i.succ.val]
    rfl

lemma iid_pack (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : ℕ) :
    (iid μ).map (pack l) = iid (blockInput μ (l+1)) := by
  let p := fun Y : ℕ → ℝ => fun ij : ℕ × Fin (l+1) => Y (slot ij.1 ij.2)
  let e := MeasurableEquiv.curry ℕ (Fin (l+1)) ℝ
  have hp : Measurable p := Measurable.of_eval fun _ => measurable_pi_apply _
  have h : (iid μ).map p = Measure.infinitePi (fun _ : ℕ × Fin (l+1) => μ) :=
    Measure.map_infinitePi_infinitePi_of_inj slot_injective
  change (iid μ).map (e ∘ p) = _
  rw [← Measure.map_map e.measurable hp, h]
  simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry
    (fun _ : ℕ => fun _ : Fin (l+1) => μ)

lemma blocks_iid (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : ℕ) :
    (iid μ).map (fun Y j => block (pack l Y j)) = iid (blockLaw μ l) := by
  let f := fun X : ℕ → Fin (l+1) → ℝ => fun j => block (X j)
  have hf : Measurable f := Measurable.of_eval fun j =>
    measurable_block.comp (measurable_pi_apply j)
  change (iid μ).map (f ∘ pack l) = _
  rw [← Measure.map_map hf (measurable_pack _), iid_pack]
  exact Measure.infinitePi_map_pi _ (fun _ => measurable_block)

/-- The kernel represents the entire conditional law of the path when all
block endpoints are fixed. Its mixture recovers the original iid model. -/
theorem path_disintegration (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : ℕ) :
    ∃ θ : Kernel (ℕ → ℝ) (ℕ → ℝ), IsMarkovKernel θ ∧
      (∀ y, θ y = (Measure.infinitePi
        (fun j => (blockLaw μ l).condKernel (y j))).map (rebuild y)) ∧
      θ ∘ₘ iid (blockLaw μ l).fst = (iid μ).map path := by
  obtain ⟨θ,hθ,ht,h⟩ := conditional_iid (blockLaw μ l).fst (blockLaw μ l).condKernel
    (measurable_rebuild (l := l))
  refine ⟨θ,hθ,ht,?_⟩
  let f := fun p : ℕ → ℝ × (Fin l → ℝ) => rebuild (fun j => (p j).1) (fun j => (p j).2)
  have hf : Measurable f := measurable_rebuild.comp
    ((Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd))
  have hb : Measurable (fun Y j => block (pack l Y j)) :=
    Measurable.of_eval fun i =>
      measurable_block.comp ((measurable_pi_apply i).comp (measurable_pack _))
  have hi {α : Type} [MeasurableSpace α] {ρ τ : Measure α}
      [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] (e : ρ = τ) : iid ρ = iid τ := by
    subst τ
    rfl
  rw [h, hi ((blockLaw μ l).disintegrate (blockLaw μ l).condKernel), ← blocks_iid]
  change ((iid μ).map (fun Y j => block (pack l Y j))).map f = _
  rw [Measure.map_map hf hb]
  congr 1
  exact funext fun Y => rebuild_packed Y l

end BeyondBox.RandomOscillation
