module

public import BeyondBox.TwistEuler.Base
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Nonnegative Euler sums over finitely supported choices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Filter
open scoped Topology

variable {D : Type*} [Zero D]

private def pack (s : Finset ℕ) (y : ↥s → D) : ℕ →₀ D :=
  Finsupp.embDomain (Function.Embedding.subtype (· ∈ s)) (Finsupp.equivFunOnFinite.symm y)

private theorem pack_apply (s : Finset ℕ) (y : ↥s → D) (p : ↥s) : pack s y p = y p :=
  Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ s))
    (Finsupp.equivFunOnFinite.symm y) p

private theorem pack_injective (s : Finset ℕ) : Function.Injective (pack (D := D) s) := by
  intro y z h
  funext p
  rw [← pack_apply s y p, h, pack_apply]

private def box (s : Finset ℕ) (A : Finset D) :=
  (Fintype.piFinset fun _ : ↥s => A).image (pack s)

private theorem box_sum (f : ℕ → D → ℝ) (h0 : ∀ p, f p 0 = 1)
    (s : Finset ℕ) (A : Finset D) :
    (∑ x ∈ box s A, x.prod f) = ∏ p ∈ s, ∑ y ∈ A, f p y := by
  rw [box, sum_image (pack_injective s).injOn, ← prod_attach]
  change _ = ∏ p : ↥s, ∑ y ∈ A, f p y
  rw [Finset.prod_univ_sum (fun _ : ↥s => A) (fun p y => f p y)]
  refine sum_congr rfl fun y _ => ?_
  rw [pack, Finsupp.prod_embDomain]
  exact Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm y) (fun p => f p) (fun p => h0 p)

private theorem cofinal_box (t : Finset (ℕ →₀ D)) :
    ∃ s A, t ⊆ box s A := by
  let s := t.biUnion Finsupp.support
  let A := t.biUnion fun u => s.image u
  refine ⟨s,A,?_⟩
  intro u hu
  refine mem_image.mpr ⟨fun p => u p, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro p
    exact mem_biUnion.mpr ⟨u,hu, mem_image.mpr ⟨p,p.property,rfl⟩⟩
  · ext p
    by_cases hp : p ∈ s
    · exact pack_apply s (fun p => u p) ⟨p,hp⟩
    · have hp' : p ∉ u.support := fun h => hp (mem_biUnion.mpr ⟨u,hu,h⟩)
      rw [Finsupp.notMem_support_iff.mp hp']
      apply Finsupp.notMem_support_iff.mp
      rw [pack, Finsupp.support_embDomain]
      exact fun h => by
        obtain ⟨j,-,h⟩ := mem_map.mp h
        exact hp (h ▸ j.property)

/-- The finite products of local masses give the sum on all finite
assignments. Both limiting inequalities follow from finite rectangles. -/
theorem euler_sum (f : ℕ → D → ℝ) (g : ℕ → ℝ)
    (h0 : ∀ p, f p 0 = 1) (hf : ∀ p x, 0 ≤ f p x)
    (hs : ∀ p, HasSum (f p) (g p)) {c : ℝ} (hc : HasProd g c) :
    HasSum (fun x : ℕ →₀ D => x.prod f) c := by
  have hp : 0 ≤ (fun x : ℕ →₀ D => x.prod f) := fun x => prod_nonneg (fun p _ => hf p (x p))
  have hle (p : ℕ) (A : Finset D) : (∑ x ∈ A, f p x) ≤ g p :=
    ((hs p).summable.sum_le_tsum A (fun _ _ => hf _ _)).trans_eq (hs p).tsum_eq
  have hg (p : ℕ) : 1 ≤ g p := by simpa [h0] using hle p {0}
  have hct : Tendsto (fun s : Finset ℕ => ∏ p ∈ s, g p) atTop (𝓝 c) := hc
  have hb (s : Finset ℕ) : (∏ p ∈ s, g p) ≤ c := by
    apply ge_of_tendsto hct
    filter_upwards [eventually_ge_atTop s] with u hu
    rw [← prod_sdiff hu]
    exact le_mul_of_one_le_left (prod_nonneg (fun p _ => zero_le_one.trans (hg p)))
      (one_le_prod₀ (fun p _ => hg p))
  have ht (t : Finset (ℕ →₀ D)) : (∑ x ∈ t, x.prod f) ≤ c := by
    obtain ⟨s,A,h⟩ := cofinal_box t
    refine (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hp x)).trans ?_
    rw [box_sum f h0 s A]
    exact (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => hf _ _))
      (fun p _ => hle p A)).trans (hb s)
  have hsm := summable_of_sum_le hp ht
  apply hsm.hasSum_iff.mpr
  refine le_antisymm (le_of_tendsto hsm.hasSum (Eventually.of_forall ht)) ?_
  refine le_of_tendsto hct (Eventually.of_forall ?_)
  intro s
  have ha : Tendsto (fun A : Finset D => ∏ p ∈ s, ∑ x ∈ A, f p x) atTop (𝓝 (∏ p ∈ s, g p)) :=
    tendsto_finsetProd s (fun p _ => hs p)
  refine le_of_tendsto ha (Eventually.of_forall ?_)
  intro A
  rw [← box_sum f h0 s A]
  exact hsm.sum_le_tsum _ (fun x _ => hp x)

end BeyondBox.TwistEuler
