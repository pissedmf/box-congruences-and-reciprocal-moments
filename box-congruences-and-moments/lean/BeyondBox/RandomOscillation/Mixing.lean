module

public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import BeyondBox.RandomOscillation.Products

/-!
# Independent conditional laws of all block interiors
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace BeyondBox.RandomOscillation

open unitInterval
open scoped ProbabilityTheory

variable {E U V A : Type*} [MeasurableSpace E] [MeasurableSpace U]
  [MeasurableSpace V] [MeasurableSpace A]

/-- Independent product samples pair coordinatewise to give iid pairs.
This allows distinct component types. -/
lemma iid_pair (β : Measure E) (ν : Measure U)
    [IsProbabilityMeasure β] [IsProbabilityMeasure ν] :
    ((iid β).prod (iid ν)).map (fun p i => (p.1 i,p.2 i)) = iid (β.prod ν) := by
  apply Measure.eq_infinitePi_generateFrom
    (C := fun _ => Set.image2 (· ×ˢ ·) {s : Set E | MeasurableSet s} {s : Set U | MeasurableSet s})
    (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod)
    (fun s t ht => ?_)
  choose! u hu v hv ht using ht
  have h1 : Set.pi (s : Set ℕ) t = Set.pi s (fun i => u i ×ˢ v i) := by
    ext x
    simp only [Set.mem_pi, mem_coe]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [← ht i hi]
  have h2 : (fun (p : (ℕ → E) × (ℕ → U)) i => (p.1 i,p.2 i)) ⁻¹'
      (Set.pi s (fun i => u i ×ˢ v i) : Set (ℕ → E × U)) =
      (Set.pi s u) ×ˢ (Set.pi s v) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, forall_and]
  rw [Measure.map_apply (by fun_prop), h1, h2, Measure.prod_prod,
    Measure.infinitePi_pi _ hu, Measure.infinitePi_pi _ hv, ← prod_mul_distrib]
  · refine prod_congr rfl fun i hi => ?_
    rw [← ht i hi, Measure.prod_prod]
  · refine .pi s.countable_toSet (fun i hi => ?_)
    rw [← ht i hi]
    exact (hu i hi).prod (hv i hi)

/-- Push a fresh random seed through a measurable family of sample maps. -/
def draw (ν : Measure U) [IsProbabilityMeasure ν] {f : E → U → A}
    (hf : Measurable (Function.uncurry f)) : Kernel E A where
  toFun x := ν.map (f x)
  measurable' := by
    apply Measure.measurable_measure.mpr
    intro s hs
    simp_rw [Measure.map_apply hf.of_uncurry_left hs]
    exact measurable_measure_prodMk_left (ν := ν) (hf hs)

instance (ν : Measure U) [IsProbabilityMeasure ν] {f : E → U → A}
    (hf : Measurable (Function.uncurry f)) : IsMarkovKernel (draw ν hf) :=
  ⟨fun x => by
    change IsProbabilityMeasure (ν.map (f x))
    infer_instance⟩

lemma draw_comp (ν : Measure U) [IsProbabilityMeasure ν] (β : Measure E)
    [IsProbabilityMeasure β] {f : E → U → A} (hf : Measurable (Function.uncurry f)) :
    draw ν hf ∘ₘ β = (β.prod ν).map (Function.uncurry f) := by
  ext s hs
  rw [Measure.bind_apply hs (draw ν hf).aemeasurable, Measure.map_apply hf hs,
    Measure.prod_apply (hf hs)]
  apply lintegral_congr
  intro x
  exact Measure.map_apply hf.of_uncurry_left hs

lemma sample_joint {f : E → U → V} {ν : Measure U} [IsProbabilityMeasure ν]
    (β : Measure E) [IsProbabilityMeasure β] (κ : Kernel E V) [IsMarkovKernel κ]
    (hf : Measurable (Function.uncurry f)) (hfκ : ∀ x, ν.map (f x) = κ x) :
    (β.prod ν).map (fun p => (p.1, f p.1 p.2)) = β ⊗ₘ κ := by
  have hm : Measurable (fun p : E × U => (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [← hfκ x, Measure.map_apply hf.of_uncurry_left (measurable_prodMk_left hs)]
  rfl

/-- Given all first coordinates, the second coordinates are conditionally
independent, each with its own kernel. The observable may use the entire
two sequences, including the infinite tail. -/
theorem conditional_iid [Nonempty V] [StandardBorelSpace V]
    (β : Measure E) [IsProbabilityMeasure β] (κ : Kernel E V) [IsMarkovKernel κ]
    {φ : (ℕ → E) → (ℕ → V) → A} (hφ : Measurable (Function.uncurry φ)) :
    ∃ θ : Kernel (ℕ → E) A, IsMarkovKernel θ ∧
      (∀ y, θ y = (Measure.infinitePi (fun j => κ (y j))).map (φ y)) ∧
      θ ∘ₘ iid β =
        (iid (β ⊗ₘ κ)).map (fun p => φ (fun i => (p i).1) (fun i => (p i).2)) := by
  obtain ⟨f,hf,hκ⟩ := κ.exists_measurable_map_eq_unitInterval
  let F (y : ℕ → E) (u : ℕ → I) := fun i => f (y i) (u i)
  have hF : Measurable (Function.uncurry F) := by
    apply Measurable.of_eval
    intro i
    have hp : Measurable fun p : (ℕ → E) × (ℕ → I) => (p.1 i, p.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact hf.comp hp
  let H := fun y u => φ y (F y u)
  have hH : Measurable (Function.uncurry H) := hφ.comp (measurable_fst.prodMk hF)
  let T (p : E × I) := (p.1, f p.1 p.2)
  have hT : Measurable T := measurable_fst.prodMk hf
  let Y := fun p : ℕ → E × V => φ (fun i => (p i).1) (fun i => (p i).2)
  have hY : Measurable Y := hφ.comp
    ((Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd))
  let τ := (volume : Measure I)
  refine ⟨draw (iid τ) hH, inferInstance, ?_, ?_⟩
  · intro y
    have heq : (iid τ).map (F y) = Measure.infinitePi (fun j => κ (y j)) := by
      have hmf (i : ℕ) : Measurable (f (y i)) := hf.of_uncurry_left
      unfold iid F
      rw [Measure.infinitePi_map_pi _ hmf]
      simp_rw [show ∀ x, τ.map (f x) = κ x from hκ]
    rw [← heq, Measure.map_map hφ.of_uncurry_left hF.of_uncurry_left]
    rfl
  · have ht : (β.prod τ).map T = β ⊗ₘ κ := sample_joint β κ hf hκ
    have hti : (iid (β.prod τ)).map (fun p i => T (p i)) = iid (β ⊗ₘ κ) := by
      unfold iid
      rw [Measure.infinitePi_map_pi _ (fun _ => hT)]
      simp only [ht]
    change _ = (iid (β ⊗ₘ κ)).map Y
    have ht' : Measurable fun p : ℕ → E × I => fun i => T (p i) :=
      Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
    have hp : Measurable fun p : (ℕ → E) × (ℕ → I) => fun i => (p.1 i, p.2 i) := by fun_prop
    rw [draw_comp, ← hti, ← iid_pair, Measure.map_map hY ht']
    exact (Measure.map_map (hY.comp ht') hp).symm

end BeyondBox.RandomOscillation
