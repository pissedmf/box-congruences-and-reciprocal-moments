module

public import BeyondBox.PlaneGlobal.Site

/-!
# Bounding the projected ranks on the global graph by the local ranks
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Scaling BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k : Type} [Field k] [IsAlgClosed k] {γ : Fin 2 → ℝ} {δ ζ : ℝ} {d E L : ℕ}
  {T : Frozen k (Fin 2) γ δ} {W : Weights T}

namespace Cone

variable (S : Cone W)

theorem projected (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ]
    (U : PlaneGlobal.Original T d E L ζ) (H : Components) (hd : 0 < d) (c : T.C) :
    ∃ J : Site W U c, coordinateRank k (S.projection c) ≤ J.F.imageDimension := by
  obtain ⟨B,hB,hS⟩ := S.lift U H hd c
  have : CharP B.K ℓ := (Algebra.charP_iff k B.K ℓ).mp inferInstance
  have hp : ℓ.Prime := Fact.out
  let J : Site W U c :=
    ⟨B,hB,constant_of_perfect _ B.constants B.ground
      (fun a => IsAlgClosed.exists_pow_nat_eq a hp.pos)⟩
  refine ⟨J,?_⟩
  rw [J.image_dimension]
  exact (hS.restrict (fun a : Low W c => a.val)).rank

theorem contradiction_of_ranks (hγ : ∀ j, γ j ≤ 1)
    (hr : ∀ c, (coordinateRank k (S.projection c):ℝ) ≤ δ*T.m c) : False := by
  have h := (image_height T).trans (Nat.add_le_add_left
    (S.lower.trans (S.upper hγ)) T.A.count)
  have h' : (T.n:ℝ) ≤ T.A.count + ((∑ c, coordinateRank k (S.projection c):ℕ):ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sum] at h'
  apply T.lower.not_ge
  rw [Finset.mul_sum]
  exact h'.trans (add_le_add le_rfl (sum_le_sum fun i _ => hr i))

end Cone

end BeyondBox.PlaneGlobal
