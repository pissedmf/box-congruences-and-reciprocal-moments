module

public import BeyondBox.Curves.Conclusion

/-!
# Adding a fixed linear measurement to the independent copies
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments BeyondBox.Curves BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

variable {ι μ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  {p k n : ℕ} [Fact p.Prime] {Λ : Finset (ι → ℕ)}
  {F : Equations ι p} {c : ι → ZMod p} {y : ZMod p}

def form (c : ι → ZMod p) (x : ι → ZMod p) := ∑ i, c i * x i

def polynomial (c : ι → ZMod p) (P : ι → Poly p) : Poly p :=
  ∑ i, Polynomial.C (algebraMap (ZMod p) (Closure p) (c i)) * P i

def fixed (μ : Type*) [Fintype μ] (c : ι → ZMod p) (y : ZMod p) :
    MvPolynomial (μ × ι) (ZMod p) :=
  (∑ r : μ, ∑ i, C (c i) * X (r,i)) - C y

def system (μ : Type*) [Fintype μ] (F : Equations ι p) (c : ι → ZMod p) (y : ZMod p) :
    Equations (μ × ι) p :=
  fixed μ c y :: univ.toList.flatMap fun r : μ => F.map (rename (Prod.mk r))

omit [DecidableEq μ] [DecidableEq ι] in
theorem mem {P : MvPolynomial (μ × ι) (ZMod p)} :
    P ∈ system μ F c y ↔ P = fixed μ c y ∨
      ∃ r : μ, ∃ Q ∈ F, rename (Prod.mk r) Q = P := by
  simp [system]

theorem supported [Nonempty μ] [Nonempty ι] (hw : Path.Window Λ)
    (hf : ∀ P ∈ F, BoxMoments.Grid.Supported Λ P) :
    ∀ P ∈ system μ F c y, BoxMoments.Grid.Supported (copies μ Λ) P := by
  intro Q hQ
  rcases mem.mp hQ with rfl|⟨r,R,hR,rfl⟩
  · rw [supported_iff]
    intro e he
    have h := copy_window (μ := μ) hw
    rcases mem_union.mp (support_sub _ _ _ he) with hl|hr
    · obtain ⟨r,_,hr⟩ := mem_biUnion.mp (support_sum hl)
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (support_sum hr)
      rw [← smul_eq_C_mul] at hi
      have he' := support_smul hi
      rw [support_X,mem_singleton] at he'
      have ha : (fun j => e j) = Pi.single (r,i) 1 := by
        rw [he']
        funext j
        simp [Finsupp.single_apply,Pi.single_apply]
      rw [ha]
      exact h.axes _
    rw [support_C] at hr
    split at hr
    · exact False.elim (notMem_empty e hr)
    have hz := mem_singleton.mp hr
    exact h.down _ (h.axes (Classical.arbitrary _)) _ fun j => by simp [hz]
  exact copy_supported (hf R hR) r

omit [DecidableEq μ] [DecidableEq ι] in
theorem root {z : μ × ι → ZMod p} (hz : ∀ r, Root F (z ∘ Prod.mk r))
    (hy : ∑ r, form c (z ∘ Prod.mk r) = y) : Root (system μ F c y) z := by
  intro Q hQ
  rcases mem.mp hQ with rfl|⟨r,R,hR,rfl⟩
  · simpa only [fixed,map_sub,map_sum,map_mul,eval_X,eval_C,sub_eq_zero,form,
      Function.comp_apply] using hy
  rw [eval_rename]
  exact hz r R hR

omit [DecidableEq μ] [DecidableEq ι] in
theorem unstack {z : μ × ι → ZMod p} {f : μ × ι → Poly p}
    (hf : OnPath (system μ F c y) k z f) :
    (∀ r, OnPath F k (z ∘ Prod.mk r) (f ∘ Prod.mk r)) ∧
      ∑ r, polynomial c (f ∘ Prod.mk r) = Polynomial.C (algebraMap (ZMod p) (Closure p) y) := by
  obtain ⟨hd,he,h⟩ := hf
  constructor
  · intro r
    refine ⟨fun _ => hd _,fun _ => he _,fun Q hQ => ?_⟩
    rw [← eval₂Hom_rename]
    exact h _ (mem.mpr (Or.inr ⟨r,Q,hQ,rfl⟩))
  have hh := h (fixed μ c y) (mem.mpr (Or.inl rfl))
  simpa only [fixed,map_sub,map_sum,map_mul,eval₂Hom_C,RingHom.comp_apply,eval₂Hom_X',
    polynomial,Function.comp_apply,sub_eq_zero] using hh

omit [DecidableEq μ] [DecidableEq ι] in
theorem rigid {x : α → ι → ZMod p} {u : α → Closure p} {P : ι → Poly p} {v : μ → α}
    (h : Parametrized F k x u P) (hp : ∃ i, 0 < (P i).natDegree)
    (hr : ¬ Moves (polynomial c P) k (u ∘ v)) :
    Rigid (system μ F c y) k (tuple x v) := by
  intro f hf
  obtain ⟨hh,he⟩ := unstack hf
  choose g hg hv using fun r => h.lift (v r) (f ∘ Prod.mk r) (hh r)
  have he' (r) (j) : f (r,j) = (P j).comp (g r) := hv r j
  obtain ⟨i,hi⟩ := hp
  have hd (r) : (g r).natDegree ≤ k := by
    have hl := hf.1 (r,i)
    rw [he',Polynomial.natDegree_comp] at hl
    exact (Nat.le_mul_of_pos_left _ hi).trans hl
  rintro ⟨r,j⟩
  have hz : (g r).natDegree = 0 := by
    by_contra hn
    apply hr
    refine ⟨g,algebraMap (ZMod p) (Closure p) y,hd,hg,?_,r,hn⟩
    simpa only [polynomial,Function.comp_apply,he',Polynomial.sum_comp,Polynomial.C_mul_comp]
      using he
  rw [he',Polynomial.natDegree_comp,hz,mul_zero]

end Weighted

end BeyondBox.SparseApplications
