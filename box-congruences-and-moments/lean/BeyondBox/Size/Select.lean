module

public import BeyondBox.Size.Window

/-!
# A worst choice valid at every positive error threshold

This avoids interchanging an unbounded intersection and an ultrafilter.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

theorem maximum {J : Type*} [Fintype J] [Nonempty J] (P : J → ℝ → Prop)
    (hm : ∀ j, ∀ a b, a ≤ b → P j a → P j b) :
    ∃ i : J, ∀ j t, P j t → P i t := by
  suffices ∀ S : Finset J, ∃ i : J, ∀ j ∈ S, ∀ t, P j t → P i t by
    obtain ⟨i,hi⟩ := this univ
    exact ⟨i,fun j => hi j (mem_univ j)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary J,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨i,hi⟩ := ih
    by_cases h : ∀ t, P a t → P i t
    · refine ⟨i,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact h
      exact hi j hj
    push Not at h
    obtain ⟨s,hs,hn⟩ := h
    refine ⟨a,fun j hj t ht => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact ht
    exact hm _ _ _ (le_of_not_ge fun he => hn (hm i _ _ he (hi j hj _ ht))) hs

namespace Window

variable (V : Window U)

theorem large (h : U.Growing) (W : ℕ) :
    ∀ᶠ i in U.l, Large (ground (U.D i) (V.A i)) W := by
  have hg : ∀ᶠ i in U.l, ∀ n : Fin (2^W), (n.val+1:(U.D i).Res) ≠ 0 := by
    rw [Filter.eventually_all]
    intro n
    simpa using h (n.val+1) (Nat.succ_pos _)
  filter_upwards [hg] with i hi n hn hl
  cases n with
  | zero => omega
  | succ n =>
    intro h₁
    have he := congrArg (ground (U.D i) (V.A i)).subtype h₁
    rw [map_natCast,map_zero,Nat.cast_succ] at he
    exact hi ⟨n,hl⟩ he

def Bad {W : ℕ} (a : ℕ) (I : U.Ring) (i : ι) (z : (U.D i).ring) (t : ℝ) :=
  ∀ y ∈ V.S a i, ¬ (U.D i).high (U.read i I * (z : U.F i)^W - y) t

theorem select (a : ℕ) (I : U.Ring) (i : ι) {r : ℕ} (W : ℕ)
    (R : Rows (U.D i) (V.A i) r) :
    ∃ j : Choices r W, ∀ k : Choices r W, ∀ t : ℝ,
      V.Bad (W := W) a I i (candidates R.v k) t →
      V.Bad (W := W) a I i (candidates R.v j) t :=
  maximum _ (fun _ _ _ h hi y hy he => hi y hy ((U.D i).lower he h))

end Window

end BeyondBox.Size
