module

public import BeyondBox.QuotientLift.Induce
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Markings of a quotient and continuity of the induced action
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {Γ G : Type*} [Group Γ] [Group G]

/-- Change the marking on a fixed quotient. -/
lemma relabel {f g : Γ →* G} (hf : Surjective f) (hg : Surjective g) (h : f.ker = g.ker) :
    ∃ a : MulAut G, ∀ x, a (f x) = g x := by
  have he (x y : Γ) : f x = f y ↔ g x = g y := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, h,
      MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  let a : G → G := fun x ↦ g (surjInv hf x)
  have ha (x : Γ) : a (f x) = g x := (he _ _).mp (surjInv_eq _ _)
  let θ : G →* G := MonoidHom.mk' a fun x y ↦ by
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_mul, ha, ha, ha, map_mul]
  have hb : Bijective θ := by
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := hf x
      obtain ⟨y, rfl⟩ := hf y
      exact (he x y).mpr ((ha x).symm.trans (hxy.trans (ha y)))
    · intro y
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨f x, ha x⟩
  exact ⟨MulEquiv.ofBijective θ hb, ha⟩

/-- There are at most `|Aut G|` markings of each kernel. The same choice of
label is used across all scales. -/
theorem marking {X : Type*} (φ : X → Γ →* G) (hφ : ∀ x, Surjective (φ x)) :
    ∃ label : X → MulAut G, ∀ x y, (φ x).ker = (φ y).ker → label x = label y → φ x = φ y := by
  let k := fun x ↦ (φ x).ker
  let rep (K : Set.range k) : X := K.property.choose
  let z (x : X) : X := rep ⟨k x, x, rfl⟩
  have hz (x : X) : k (z x) = k x := (show k x ∈ Set.range k from ⟨x,rfl⟩).choose_spec
  have hc (x y : X) (h : k x = k y) : z x = z y :=
    congrArg rep (Subtype.ext h)
  have ha (x : X) := relabel (hφ (z x)) (hφ x) (hz x)
  refine ⟨fun x ↦ (ha x).choose, fun x y hk he ↦ DFunLike.ext _ _ fun s ↦ ?_⟩
  change (ha x).choose = (ha y).choose at he
  have e := (ha x).choose_spec s
  rw [he, hc x y hk, (ha y).choose_spec] at e
  exact e.symm

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

open Filter Topology

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- The kernel contains an identity neighbourhood. For finite target groups
with the discrete topology this is the continuity condition. -/
def OpenKernel {A : Type*} [One A] (f : Γ → A) := ∀ᶠ s in 𝓝 (1 : Γ), f s = 1

namespace Coordinates.Chart.Roots

variable {C : D.Chart q U} (R : C.Roots)

lemma eventually_raw (hq : OpenKernel q) (hr : ∀ u, OpenKernel (R.atStab u)) (i : I) :
    OpenKernel (fun s ↦ R.raw s i) := by
  have ht : Tendsto (fun s : Γ ↦ (C.t i)⁻¹ * (s * C.t i)) (𝓝 1) (𝓝 1) := by
    have h : Continuous (fun s : Γ ↦ (C.t i)⁻¹ * (s * C.t i)) :=
      continuous_const.mul (continuous_id.mul continuous_const)
    simpa using h.tendsto (1 : Γ)
  filter_upwards [hq, ht.eventually (hr (C.index i))] with s hs he
  rw [raw, back, act_ker hs]
  exact he

lemma lift_open [Finite I] (hq : OpenKernel q) (hr : ∀ u, OpenKernel (R.atStab u)) :
    OpenKernel R.lift := by
  have ha : ∀ᶠ s in 𝓝 (1 : Γ), ∀ i, R.raw s i = 1 :=
    eventually_all.mpr (fun i ↦ R.eventually_raw hq hr i)
  filter_upwards [hq, ha] with s hs he
  apply D.ext
  · rw [R.proj_lift, hs, map_one]
  intro i
  rw [R.p_lift, transport, act_ker hs, he, mul_one, mul_inv_cancel, D.p_one]

end Coordinates.Chart.Roots
end BeyondBox.QuotientLift
