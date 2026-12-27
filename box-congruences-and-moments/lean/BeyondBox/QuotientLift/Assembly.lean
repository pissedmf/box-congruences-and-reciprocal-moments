module

public import BeyondBox.QuotientLift.Full
public import BeyondBox.QuotientLift.Discriminant

/-!
# Assembling independent orbit families over the fixed quotient
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

open Finset

universe w

variable [TopologicalSpace Γ] {C : D.Chart q U} {L : Arithmetic D.π q} {A : U → Type*}

/-- Places and valuations of each family of ideals. The exceptional
valuations are constant. Elsewhere the marked action detects support,
and the allowed ideals are squarefree there. -/
structure Valuations (C : D.Chart q U) (A : U → Type w)
    (ρ : ∀ u, A u → C.stabilizer u →* FivePerm) where
  Place : U → Type w
  v : ∀ u, A u → Place u → ℕ
  ext : ∀ u x y, (∀ P, v u x P = v u y P) → x = y
  bad : ∀ u, Place u → Prop
  fixed : ∀ u P, bad u P → ∀ x y, v u x P = v u y P
  sq : ∀ u P, ¬bad u P → ∀ x, v u x P ≤ 1
  inertia : ∀ u, Place u → Subgroup (C.stabilizer u)
  support : ∀ u P, ¬bad u P → ∀ x,
    0 < v u x P ↔ ∃ s ∈ inertia u P, ρ u x s ≠ 1

omit [TopologicalSpace Γ] in
lemma Valuations.injective {ρ : ∀ u, A u → C.stabilizer u →* FivePerm}
    (V : Valuations C A ρ) (u : U) : Injective (ρ u) := by
  intro x y he
  apply V.ext
  intro P
  by_cases hb : V.bad u P
  · exact V.fixed _ _ hb _ _
  have hs : 0 < V.v u x P ↔ 0 < V.v u y P := by
    rw [V.support _ _ hb, V.support _ _ hb, he]
  have h₁ := V.sq _ _ hb x
  have h₂ := V.sq _ _ hb y
  omega

/-- Input from the orbitwise quintic constructions. The tests use the
same absolute Frobenius elements for every admissible ideal. -/
structure Families (C : D.Chart q U) (L : Arithmetic D.π q) (A : U → Type*) where
  norm : ∀ u, A u → ℕ
  positive : ∀ u x, 0 < norm u x
  ρ : ∀ u, A u → C.stabilizer u →* FivePerm
  sign : ∀ u x s, Perm.sign (ρ u x s) = D.χ (q s) (C.base u)
  cont : ∀ u x, OpenKernel (fun s ↦ if h : s ∈ C.stabilizer u then ρ u x ⟨s,h⟩ else 1)
  values : Valuations C A ρ
  tests : ∀ u, ∀ n : ℕ, n = 3 ∨ n = 5 → ∃ s : Γ, q s = 1 ∧
    ∀ i x, let g := ρ (C.index i) x ⟨C.back s i, C.back_mem s i⟩
           (i = C.base u → orderOf g = n) ∧ (i ≠ C.base u → g = 1)
  inertia : ∀ p : ℕ, p.Prime → p ∉ L.bad → ∀ s ∈ L.inertia p, ∀ i x,
    let g := ρ (C.index i) x ⟨C.back s i, C.back_mem s i⟩
    g ^ 2 = 1 ∧ (g ≠ 1 → p ∣ norm (C.index i) x)

namespace Families

variable (F : Families C L A)

def roots (x : ∀ u, A u) : C.Roots where
  ρ u := F.ρ u (x u)
  sign u := F.sign u (x u)

lemma raw (x : ∀ u, A u) (s : Γ) (i : I) :
    (F.roots x).raw s i = F.ρ (C.index i) (x (C.index i)) ⟨C.back s i, C.back_mem s i⟩ :=
  (F.roots x).atStab_apply _ _ _

lemma test (x : ∀ u, A u) (n : ℕ) (h : n = 3 ∨ n = 5) (u : U) :
    (F.roots x).Test u n := by
  obtain ⟨s, hs, ht⟩ := F.tests u n h
  refine ⟨s, hs, ?_, fun i hi ↦ ?_⟩
  · rw [F.raw]
    exact (ht _ _).1 rfl
  · rw [F.raw]
    exact (ht _ _).2 hi

lemma distinct : Injective (fun x ↦ (F.roots x).lift) := by
  intro x y e
  change (F.roots x).lift = (F.roots y).lift at e
  funext u
  apply F.values.injective
  apply DFunLike.ext
  intro s
  change (F.roots x).ρ u s = (F.roots y).ρ u s
  rw [← (F.roots x).recover, ← (F.roots y).recover, e]

variable [Finite I] [IsTopologicalGroup Γ]

theorem realizes (hq : Surjective q) (hc : OpenKernel q) (x : ∀ u, A u) :
    Realization D.π q (F.roots x).lift where
  onto := (F.roots x).surjective hq (F.test x _ (.inl rfl)) (F.test x _ (.inr rfl))
  cont := (F.roots x).lift_open hc (fun u ↦ F.cont u (x u))
  over := (F.roots x).proj_lift

theorem disc_le [Fintype U] (hq : Surjective q) (hc : OpenKernel q) (x : ∀ u, A u) :
    L.disc (F.roots x).lift.ker ≤
      L.exceptional * (∏ u, F.norm u (x u)) ^ (Nat.card G / 2) := by
  apply L.disc_le (F.realizes hq hc x) (prod_pos (fun u _ ↦ F.positive u _))
  intro p hp hb s hs
  have hd := F.inertia p hp hb s hs
  have ha := (F.roots x).inertia (show q s = 1 from L.ker p hp hb hs) (fun i ↦ by
    rw [F.raw]
    exact (hd i _).1)
  refine ⟨ha.1, fun h ↦ ?_⟩
  obtain ⟨i,hi⟩ := ha.2 h
  rw [F.raw] at hi
  exact dvd_trans ((hd i _).2 hi) (dvd_prod_of_mem _ (mem_univ (C.index i)))

end Families
end BeyondBox.QuotientLift
