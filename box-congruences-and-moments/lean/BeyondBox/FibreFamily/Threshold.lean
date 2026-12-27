module

public import BeyondBox.FibreFamily.Model

/-!
# Uniform thresholds for the differential rank bound and formal test truncation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {d : ℕ} {δ : ℝ}

theorem denominator (hδ : 0 < δ) : ∃ N : ℕ, 0 < N ∧ 8 ≤ δ*N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8/δ)
  have h : (0:ℝ) < N := lt_trans (by positivity) hN
  exact ⟨N,Nat.cast_pos.mp h,by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hN).le⟩

theorem rank_thresholds (hd : 0 < d) (hδ : 0 < δ) :
    ∃ m₀ p₀ : ℕ, ∀ {K k : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
      {z r : K} {m b p : ℕ} [CharP K p] {R : Root D A r m} {γ : Fin 2 → ℝ}
      (T : Formal R γ d b k), m₀ ≤ m → p₀ ≤ p → p.Prime →
      GaussField D A z → T.profile → T.dense → δ*m < T.imageDimension →
      ∃ j : Fin 2, Indep D A ((T.raw.contact.cleared z).point j) z
        (insert r ∅) (⌊δ*m/4⌋₊+1) := by
  obtain ⟨N,hn,hl⟩ := denominator hδ
  refine ⟨3*N,d^(12*N),?_⟩
  intro K k _ _ D A z r m b p _ R γ T hm hp hprime G H hA hi
  exact (T.special H hA).independent G hd hprime hn hm hl hδ hi hp

theorem truncation_threshold (d : ℕ) (s : Finset Test) :
    ∃ c : ℕ, ∀ {K k : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
      {r : K} {m b : ℕ} {R : Root D A r m} {γ : Fin 2 → ℝ}
      (T : Formal R γ d b k), c*b ≤ m → ∀ P ∈ s,
      (T.raw.passes P ↔ T.passes P) ∧
      (T.raw.swap.passes P ↔ T.passes P.turned) := by
  refine ⟨s.sup (fun P => allowance P d),?_⟩
  intro K k _ _ D A r m b R γ T hm P hp
  have hl : allowance P d ≤ s.sup (fun Q => allowance Q d) :=
    le_sup (f := fun Q => allowance Q d) hp
  have hh : allowance P d * b ≤ 2*m :=
    (Nat.mul_le_mul_right b hl).trans (hm.trans (by omega))
  refine ⟨T.passes_iff P hh, (T.raw.passes_swap P).trans (T.passes_iff P.turned ?_)⟩
  rwa [allowance,Test.degree]

end BeyondBox.FibreFamily
