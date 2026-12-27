module

public import BeyondBox.Curves.Scalar
public import BoxMoments.Witness.Integral

/-!
# A positive integral lift with the prescribed degree in each row
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment.Lift

variable {ι : Type*} {t p : ℕ} {Λ : Finset (ι → ℕ)}

/-- The zero residue is represented by p. -/
def representative (z : ZMod p) : ℤ := if z = 0 then p else z.val

theorem rep_bounds [NeZero p] (z : ZMod p) :
    0 < representative z ∧ representative z ≤ p := by
  unfold representative
  split_ifs with h
  · exact ⟨by exact_mod_cast NeZero.pos p,le_rfl⟩
  exact ⟨by exact_mod_cast ZMod.val_pos.mpr h,by exact_mod_cast z.val_lt.le⟩

theorem rep_cast [NeZero p] (z : ZMod p) : (representative z : ZMod p) = z := by
  unfold representative
  split_ifs with h
  · rw [Int.cast_natCast,ZMod.natCast_self,h]
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

def degree (d : Fin t → ℕ) (J : Fin t ↪ Λ) : Λ → ℕ :=
  Function.extend J d (fun _ => 0)

def row (J : Fin t ↪ Λ) (G : Fin t → MvPolynomial ι (ZMod p)) : Λ → MvPolynomial ι (ZMod p) :=
  Function.extend J G (fun _ => 0)

variable (d : Fin t → ℕ) (J : Fin t ↪ Λ) (G : Fin t → MvPolynomial ι (ZMod p))

theorem degree_row (j : Fin t) : degree d J (J j) = d j :=
  J.injective.extend_apply d (fun _ => 0) j

theorem row_at (j : Fin t) : row J G (J j) = G j :=
  J.injective.extend_apply G (fun _ => 0) j

theorem degree_else {i : Λ} (hi : i ∉ Set.range J) : degree d J i = 0 := by
  exact Function.extend_apply' d (fun _ => 0) i hi

theorem row_else {i : Λ} (hi : i ∉ Set.range J) : row J G i = 0 := by
  exact Function.extend_apply' G (fun _ => 0) i hi

theorem row_bound (hd : ∀ j, (G j).totalDegree ≤ d j) (i : Λ) :
    (row J G i).totalDegree ≤ degree d J i := by
  by_cases hi : i ∈ Set.range J
  · obtain ⟨j,rfl⟩ := hi
    rw [degree_row,row_at]
    exact hd j
  rw [row_else J G hi]
  simp

variable [Fintype ι]

/-- The matrix is square. A padded row has just the constant p. -/
def coefficients (u : Systems.Entries Λ) : ℤ :=
  if ∑ l, u.2.val l ≤ degree d J u.1
  then representative (Grid.array (row J G u.1) u.2.val)
  else 0

theorem above (i e : Λ) (h : degree d J i < ∑ l, e.val l) :
    coefficients d J G (i,e) = 0 := ite_eq_right h.not_ge

variable [NeZero p]

theorem bounds (i e : Λ) (h : ∑ l, e.val l ≤ degree d J i) :
    0 < coefficients d J G (i,e) ∧ coefficients d J G (i,e) ≤ p := by
  rw [coefficients,ite_eq_left h]
  exact rep_bounds _

theorem nonneg (i e : Λ) :
    0 ≤ coefficients d J G (i,e) ∧ coefficients d J G (i,e) ≤ p := by
  rcases le_or_gt (∑ l, e.val l) (degree d J i) with h|h
  · have hh := bounds d J G i e h
    exact ⟨hh.1.le,hh.2⟩
  rw [above d J G i e h]
  simp

theorem cast (hd : ∀ j, (G j).totalDegree ≤ d j) (i e : Λ) :
    (coefficients d J G (i,e) : ZMod p) = Grid.array (row J G i) e.val := by
  unfold coefficients
  split_ifs with h
  · exact rep_cast _
  rw [Int.cast_zero]
  by_contra hn
  exact h (Grid.mem_simplex.mp (Grid.simplex_supported
    (row_bound d J G hd i) e.val (Ne.symm hn)))

theorem positive (hz : (0 : ι → ℕ) ∈ Λ) {x : ι → ℤ}
    (hx : ∀ l, 0 < x l) (i : Λ) : 0 < Systems.evaluate Λ (coefficients d J G) i x := by
  simp only [Systems.evaluate,Systems.linear,LinearMap.coe_mk,AddHom.coe_mk,
    Int.cast_id,Systems.monomials]
  refine sum_pos' (fun e _ => mul_nonneg (nonneg d J G i e).1
    (prod_nonneg fun l _ => pow_nonneg (hx l).le _)) ?_
  let e : Λ := ⟨0,hz⟩
  exact ⟨e,mem_univ _,mul_pos (bounds d J G i e (by simp [e])).1
    (prod_pos fun l _ => pow_pos (hx l) _)⟩

theorem support_iff (i e : Λ) :
    coefficients d J G (i,e) ≠ 0 ↔ ∑ l, e.val l ≤ degree d J i := by
  constructor
  · intro h
    exact le_of_not_gt fun h' => h (above d J G i e h')
  exact fun h => (bounds d J G i e h).1.ne'

theorem size (u : Systems.Entries Λ) : (coefficients d J G u).natAbs ≤ p := by
  obtain ⟨i,e⟩ := u
  have h := nonneg d J G i e
  rw [← Int.ofNat_le,Int.natCast_natAbs,abs_of_nonneg h.1]
  exact h.2

end BeyondBox.ModularMoment.Lift
