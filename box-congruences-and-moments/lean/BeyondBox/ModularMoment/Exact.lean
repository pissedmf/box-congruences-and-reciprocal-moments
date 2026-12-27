module

public import BeyondBox.ModularMoment.Specialize

/-!
# Diameter-independent exact equations in characteristic zero
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
  {t : ℕ} {k : Fin t → ℕ} {ε C₀ L : ℝ}

/-- Only the small-box estimate is needed for exact equations. -/
def short (k : Fin t → ℕ) (N p : ℕ) : Prop := ∀ j, N ^ k j ≤ p

theorem loss_eq_one {N p : ℕ} [NeZero p] (h : short k N p) : loss k N p = 1 := by
  refine prod_eq_one fun j _ => max_eq_left ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p),one_mul]
  exact_mod_cast h j

/-- This constant is entirely determined by the finite-field bound.
Neither the characteristic-zero domain nor the moment order enters it. -/
theorem exact_bound (V : MappingIncidences R) (H : Estimate k (short k) ε C₀ L)
    (A : Finset R) (ha : A.Nonempty) (hd : ((A+A).card:ℝ) ≤ C₀ * A.card)
    (w : A → ℂ) (s : ℕ) :
    ∃ J : ℝ, matching k (fun x : A => (x : R)) w s = (J:ℂ) ∧ 0 ≤ J ∧
      J ≤ L * (A.card:ℝ)^ε * (A.card:ℝ)^(s - ∑ j, k j) * mass univ w ^ s := by
  obtain ⟨p,hp,hm,a,hi,hc,hu⟩ := specialize V k A s (∑ j, A.card ^ k j)
  let : Fact p.Prime := ⟨hp⟩
  have hs : short k A.card p := fun j =>
    le_trans (single_le_sum (f := fun j => A.card ^ k j)
      (fun _ _ => Nat.zero_le _) (mem_univ j)) hm.le
  refine ⟨moment k a w s, (hu w).trans (moment_eq_matching _ _ _ _).symm,
    moment_nonneg _ _ _ _, ?_⟩
  have h := H.list a hi (by rw [Fintype.card_coe]; exact ha.card_pos)
    (by rw [Fintype.card_coe,hc]; exact hd) (by rw [Fintype.card_coe]; exact hs) w s
  rwa [Fintype.card_coe,loss_eq_one hs,mul_one] at h

def solutions (k : Fin t → ℕ) (A : Finset R) (s : ℕ) :=
  (univ : Finset ((Fin s → A) × (Fin s → A))).filter fun v =>
    values k (fun x : A => (x:R)) v.1 = values k (fun x : A => (x:R)) v.2

omit [IsDomain R] [CharZero R] in
theorem unit_matching (k : Fin t → ℕ) (A : Finset R) (s : ℕ) :
    matching k (fun x : A => (x:R)) (fun _ => 1) s = ((solutions k A s).card:ℂ) := by
  unfold solutions
  rw [← sum_boole, Fintype.sum_prod_type]
  simp [matching,wt]

theorem solution_count (V : MappingIncidences R) (H : Estimate k (short k) ε C₀ L)
    (A : Finset R) (ha : A.Nonempty) (hd : ((A+A).card:ℝ) ≤ C₀ * A.card)
    (s : ℕ) :
    A.card ^ s ≤ (solutions k A s).card ∧
      ((solutions k A s).card:ℝ) ≤ L * (A.card:ℝ)^ε *
        (A.card:ℝ)^(s - ∑ j, k j) * (A.card:ℝ)^s := by
  constructor
  · let d (x : Fin s → A) := (x,x)
    have hi : Function.Injective d := fun _ _ h => congrArg Prod.fst h
    have hs : univ.image d ⊆ solutions k A s := by
      intro x hx
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    simpa [card_image_of_injective _ hi] using card_le_card hs
  obtain ⟨J,hJ,_,hb⟩ := exact_bound V H A ha hd (fun _ => 1) s
  rw [unit_matching,← Complex.ofReal_natCast,Complex.ofReal_inj] at hJ
  simpa [hJ,mass] using hb

end BeyondBox.ModularMoment
