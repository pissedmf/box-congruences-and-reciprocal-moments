module

public import BeyondBox.Size.Contact

/-!
# Linear combinations and brackets of filtered coefficient derivations
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

variable {D : Scale K} {A : Subfield K} {z : K} {S : Set K}
  {B C : Derivation ℤ K K}

structure Allowed (D : Scale K) (A : Subfield K) (z : K) (S : Set K)
    (B : Derivation ℤ K K) : Prop where
  good : ∀ x t, D.high x t → D.high (B x) t
  ground : ∀ x ∈ A, B x ∈ A
  fixed : B z = 0
  kills : ∀ x ∈ S, B x = 0

namespace Allowed

theorem mix (hb : Allowed D A z S B) (hc : Allowed D A z S C) (j : ℕ) :
    Allowed D A z S ((j:K) • B + C) := by
  constructor
  · intro x t h
    rw [add_apply,smul_apply,smul_eq_mul]
    have hh : D.high (j:K) 0 := (D.integral _).mpr (natCast_mem _ _)
    exact D.add (D.lower (D.mul hh (hb.good _ _ h)) (by simp)) (hc.good _ _ h)
  · intro x h
    rw [add_apply,smul_apply,smul_eq_mul]
    exact A.add_mem (A.mul_mem (natCast_mem _ _) (hb.ground _ h)) (hc.ground _ h)
  · simp [hb.fixed,hc.fixed]
  intro x hx
  simp [hb.kills _ hx,hc.kills _ hx]

theorem bracket (hb : Allowed D A z S B) (hc : Allowed D A z S C) :
    Allowed D A z S ⁅B,C⁆ := by
  constructor
  · intro x t h
    rw [Derivation.commutator_apply]
    exact D.sub (hb.good _ _ (hc.good _ _ h)) (hc.good _ _ (hb.good _ _ h))
  · intro x h
    rw [Derivation.commutator_apply]
    exact A.sub_mem (hb.ground _ (hc.ground _ h)) (hc.ground _ (hb.ground _ h))
  · rw [Derivation.commutator_apply,hc.fixed,hb.fixed,map_zero,map_zero,sub_zero]
  intro x hx
  rw [Derivation.commutator_apply,hc.kills x hx,hb.kills x hx,map_zero,map_zero,sub_zero]

theorem powers (hb : Allowed D A z S B) (i : ℤ) : B (z^i) = 0 := by
  have he (x : K) (h : B x = 0) (n : ℕ) : B (x^n) = 0 := by
    rw [Derivation.leibniz_pow,h]
    simp
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact he _ hb.fixed _
  | negSucc n =>
    rw [zpow_negSucc,Derivation.leibniz_inv,he _ hb.fixed,smul_zero]

theorem stable {l u : ℕ} (hb : Allowed D A z S B) {x : K}
    (h : x ∈ space A z l u a) : B x ∈ space A z l u a := by
  let M := space A z l u a
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [hb.powers]
    exact M.zero_mem
  | zero => rw [map_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
  | smul c x hx ih =>
    change B ((c:K)*x) ∈ _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm x]
    exact M.add_mem (M.smul_mem c ih) (M.smul_mem (⟨_,hb.ground _ c.property⟩ : A) hx)

end Allowed

end BeyondBox.Size
