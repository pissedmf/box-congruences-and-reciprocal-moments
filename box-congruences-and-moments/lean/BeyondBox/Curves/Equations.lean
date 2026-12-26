module

public import BeyondBox.Curves.Scalar

/-!
# The polynomial system of independent copies and one fixed sum
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments
open scoped Classical

namespace BeyondBox.Curves

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  {Λ : Finset (ι → ℕ)} {p k : ℕ} [Fact p.Prime]

def sumEq (μ : Type*) [Fintype μ] (i : ι) (y : ZMod p) : MvPolynomial (μ × ι) (ZMod p) :=
  (∑ r : μ, X (r,i)) - C y

def system (μ : Type*) [Fintype μ] (F : Equations ι p) (i : ι) (y : ZMod p) :
    Equations (μ × ι) p :=
  sumEq μ i y :: univ.toList.flatMap fun r : μ => F.map (rename (Prod.mk r))

variable {F : Equations ι p} {i : ι} {y : ZMod p}

omit [DecidableEq μ] [DecidableEq ι] [Fintype ι] in
theorem mem_system {P : MvPolynomial (μ × ι) (ZMod p)} :
    P ∈ system μ F i y ↔ P = sumEq μ i y ∨
      ∃ r : μ, ∃ Q ∈ F, rename (Prod.mk r) Q = P := by
  simp [system]

theorem sum_supported [Nonempty μ] (hw : Path.Window Λ) (i : ι) (y : ZMod p) :
    BoxMoments.Grid.Supported (copies μ Λ) (sumEq μ i y) := by
  rw [supported_iff]
  intro e he
  have h := copy_window (μ := μ) hw
  rcases mem_union.mp (support_sub _ _ _ he) with hl|hr
  · obtain ⟨r,_,hr⟩ := mem_biUnion.mp (support_sum hl)
    rw [support_X,mem_singleton] at hr
    have he' : (fun j => e j) = Pi.single (r,i) 1 := by
      rw [hr]
      funext j
      simp [Finsupp.single_apply,Pi.single_apply]
    rw [he']
    exact h.axes _
  · rw [support_C] at hr
    split at hr
    · exact False.elim (notMem_empty e hr)
    have hz := mem_singleton.mp hr
    obtain ⟨r⟩ := ‹Nonempty μ›
    exact h.down _ (h.axes (r,i)) _ fun j => by simp [hz]

theorem supported [Nonempty μ] (hw : Path.Window Λ)
    (hf : ∀ P ∈ F, BoxMoments.Grid.Supported Λ P) :
    ∀ P ∈ system μ F i y, BoxMoments.Grid.Supported (copies μ Λ) P := by
  intro P hP
  rcases mem_system.mp hP with rfl|⟨r,Q,hq,rfl⟩
  · exact sum_supported hw i y
  · exact copy_supported (hf Q hq) r

omit [DecidableEq μ] [DecidableEq ι] [Fintype ι] in
theorem root_system {x : μ × ι → ZMod p} (hx : ∀ r, Root F (x ∘ Prod.mk r))
    (hy : ∑ r, x (r,i) = y) : Root (system μ F i y) x := by
  intro P hP
  rcases mem_system.mp hP with rfl|⟨r,Q,hq,rfl⟩
  · simp only [sumEq,map_sub,map_sum,eval_X,eval_C,hy,sub_self]
  · rw [eval_rename]
    exact hx r Q hq

omit [DecidableEq μ] [DecidableEq ι] [Fintype ι] in
theorem unstack {x : μ × ι → ZMod p} {f : μ × ι → Poly p}
    (hf : OnPath (system μ F i y) k x f) :
    (∀ r, OnPath F k (x ∘ Prod.mk r) (f ∘ Prod.mk r)) ∧
      ∑ r, f (r,i) = Polynomial.C (algebraMap (ZMod p) (Closure p) y) := by
  obtain ⟨hd,he,h⟩ := hf
  constructor
  · intro r
    refine ⟨fun _ => hd _,fun _ => he _,fun Q hQ => ?_⟩
    rw [← eval₂Hom_rename]
    exact h _ (mem_system.mpr (Or.inr ⟨r,Q,hQ,rfl⟩))
  · have hh := h (sumEq μ i y) (mem_system.mpr (Or.inl rfl))
    rw [sumEq,map_sub,map_sum,eval₂Hom_C,RingHom.comp_apply] at hh
    simpa only [eval₂Hom_X'] using sub_eq_zero.mp hh

end BeyondBox.Curves
