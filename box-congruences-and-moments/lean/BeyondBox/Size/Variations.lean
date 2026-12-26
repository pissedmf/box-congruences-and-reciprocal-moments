module

public import BeyondBox.Size.Echelon

/-!
# The space of polynomial first variations over the residue ground field
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {K : Type} [Field K] {r : ℕ}

open BoxMoments BoxMoments.Scaling

variable {D : Scale K} {A : Subfield K} {x z : K} {S : Set K} {T : D.Res}
  {B C : Derivation ℤ K K}

theorem Allowed.times (h : Allowed D A z S B) {c : K} (hc : c ∈ A) (hu : D.high c 0) :
    Allowed D A z S (c • B) := by
  constructor
  · intro y t hy
    rw [smul_apply,smul_eq_mul]
    exact D.lower (D.mul hu (h.good _ _ hy)) (by simp)
  · intro y hy
    rw [smul_apply,smul_eq_mul]
    exact A.mul_mem hc (h.ground _ hy)
  · simp [h.fixed]
  intro y hy
  simp [h.kills _ hy]

theorem Allowed.add (h : Allowed D A z S B) (g : Allowed D A z S C) :
    Allowed D A z S (B+C) := by simpa using h.mix g 1

theorem Allowed.zero : Allowed D A z S 0 := by
  constructor
  · intro _ _ _; exact D.zero _
  · intro _ _; exact A.zero_mem
  · rfl
  intro _ _; rfl

def possible (D : Scale K) (A : Subfield K) (x z : K) (S : Set K) (T : D.Res) :
    Submodule (ground D A) (Polynomial (ground D A)) where
  carrier := {p | ∃ B, Allowed D A z S B ∧ ∃ y : D.ring,
    B x = (y:K) ∧ D.red y = aeval T p}
  zero_mem' := ⟨0,Allowed.zero,0,rfl,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro p q ⟨B,hb,b,he,hf⟩ ⟨C,hc,c,hg,hh⟩
    exact ⟨_,hb.add hc,b+c,by rw [add_apply,he,hg];rfl,
      by rw [map_add,map_add,hf,hh]⟩
  smul_mem' := by
    rintro ⟨u,y,hy,rfl⟩ p ⟨B,hb,b,he,hf⟩
    refine ⟨_,hb.times hy (D.nonnegative y),y*b,?_,?_⟩
    · rw [smul_apply,smul_eq_mul,he]; rfl
    rw [map_mul,hf,map_smul]
    rfl

def Indep (D : Scale K) (A : Subfield K) (x z : K) (S : Set K) (r : ℕ) : Prop :=
  ∃ T : D.Res, Transcendental (ground D A) T ∧
    ∃ p : Fin (r+1) → Polynomial (ground D A), LinearIndependent (ground D A) p ∧
      ∀ i, p i ∈ possible D A x z S T

theorem rows (h : Indep D A x z S r) :
    ∃ R : Rows D A r, ∀ i, ∃ B, Allowed D A z S B ∧ B x = (R.v i:K) := by
  obtain ⟨T,hT,p,hp,he⟩ := h
  let M := Submodule.span (ground D A) (Set.range p)
  have hf : Module.Finite (ground D A) M :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have hr : r+1 ≤ Module.finrank (ground D A) M := by
    rw [show Module.finrank (ground D A) M = Fintype.card (Fin (r+1)) from
      finrank_span_eq_card hp,Fintype.card_fin]
  obtain ⟨a,ha,hd⟩ := echelon (K := ground D A) (M := M) (r+1) M.subtype M.subtype_injective hr
  have hl : M ≤ possible D A x z S T := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact he i)
  choose B hB y hy hz using fun i => hl (a i).property
  exact ⟨⟨T,hT,fun i => a i,ha,hd,y,hz⟩,fun i => ⟨B i,hB i,hy i⟩⟩

end BeyondBox.Size
