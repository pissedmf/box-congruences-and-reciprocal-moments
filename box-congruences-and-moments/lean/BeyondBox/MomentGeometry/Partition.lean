module

public import BeyondBox.MomentGeometry.Obstruction
public import BeyondBox.MomentGeometry.Transfer
public import BeyondBox.MomentGeometry.Uniform

/-!
# A partition with two uniform cardinality estimates for the critical moment
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry

open scoped Pointwise

variable {t K p : ℕ} {k : Fin t → ℕ} {ε C₀ : ℝ}

theorem Counts.relax {ι A τ : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    {pick : (ι → A) → Finset ι} {F : (ι → A) → τ} {B B' C : ℝ}
    (h : Counts pick F B C) (hb : B ≤ B') : Counts pick F B' C :=
  ⟨h.completion,fun I z ν => (h.fibre I z ν).trans hb⟩

theorem small [Fact p.Prime] {A : Finset (ZMod p)} {B C : ℝ}
    (hB : (p : ℝ) ^ K ≤ B) (hC : 1 ≤ C) :
    Counts (fun _ => univ) (powers (ι := Fin K) (A := A) k) B C := by
  constructor
  · intro I y
    apply le_trans _ hC
    rw [Nat.cast_le_one]
    refine card_le_one.mpr fun x hx w hw => ?_
    obtain ⟨h,hx'⟩ := (passed hx).2
    subst I
    exact funext fun i => congrFun (hx'.trans (passed hw).2.2.symm) ⟨i,mem_univ _⟩
  · intro I z ν
    refine (Nat.cast_le.mpr (card_le_univ _)).trans ?_
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
    have hs := card_le_univ A
    rw [ZMod.card] at hs
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hs) K).trans hB

/-- Combining generic exclusion with the regular count, including all
small primes. The front factors are chosen before the field and the set. -/
theorem of_independent (k : Fin t → ℕ) (admissible : ℕ → ℕ → Prop)
    (he : 0 < ε) (hg : ∀ a, Independent (Fin (∑ j, k j)) k a)
    (arith : RegularInput k admissible ε C₀) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty →
      ((A + A).card : ℝ) ≤ C₀ * A.card → admissible A.card p →
      ∃ pick, Counts pick (powers (ι := Fin (∑ j, k j)) (A := A) k)
        (D * (A.card : ℝ) ^ ε * cost k A.card p) C := by
  obtain ⟨a,D,hD,h⟩ := uniform he arith
  obtain ⟨b,hb⟩ := hypersurface (hg a)
  let n := ∑ j, k j
  let D' := max D ((b : ℝ) ^ n)
  have hD' : D ≤ D' := le_max_left _ _
  have hC : 1 ≤ (capacity b n : ℝ) := by
    exact_mod_cast (show 1 ≤ capacity b n by unfold capacity; exact Nat.one_le_pow _ _ (by omega))
  refine ⟨D',capacity b n,hD.trans hD',hC,fun p _ A hA hAA hu => ?_⟩
  rcases le_or_gt p b with hs|hs
  · refine ⟨_,small (K := n) ?_ hC⟩
    rw [mul_assoc]
    exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) n).trans
      (le_max_right _ _)).trans (le_mul_of_one_le_right
        (zero_le_one.trans (hD.trans hD')) (one_cost (card_pos.mpr hA) he _ _))
  have hp (m : ℕ) (hm : 0 < m) (hmb : m ≤ b) : (m : Closure p) ≠ 0 := by
    intro hz
    exact (not_le.mpr (hmb.trans_lt hs)) (Nat.le_of_dvd hm
      ((CharP.cast_eq_zero_iff (Closure p) p m).mp hz))
  obtain ⟨P,hP,hd,hm⟩ := hb (Closure p) hp
  obtain ⟨pick,hpick⟩ := from_test (tests hP hd hm) (h p A hA hAA hu)
  rw [Fintype.card_fin] at hpick
  exact ⟨pick,hpick.relax (scale_cost hD' _ _ _ _)⟩

theorem counts (k : Fin t → ℕ) (admissible : ℕ → ℕ → Prop)
    (he : 0 < ε) (geom : GenericInput k) (arith : RegularInput k admissible ε C₀) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty →
      ((A + A).card : ℝ) ≤ C₀ * A.card → admissible A.card p →
      ∃ pick, Counts pick
        (fun x : Fin (∑ j, k j) → A => fun j => ∑ i, (x i : ZMod p) ^ k j)
        (D * (A.card : ℝ) ^ ε * ∏ j, max 1 ((A.card : ℝ) ^ k j / p)) C :=
  of_independent k admissible he (fun a _ _ _ _ _ _ _ _ hx => generic geom hx a) arith

end BeyondBox.MomentGeometry
