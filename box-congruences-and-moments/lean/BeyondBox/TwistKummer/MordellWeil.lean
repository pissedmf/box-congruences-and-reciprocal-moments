module

public import BeyondBox.TwistKummer.Families
public import Mathlib.Data.Fintype.EquivFin

/-!
# From a single Mordell–Weil height pairing to the tuple bound
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistKummer

variable {I : Type*} [Fintype I] {f : ℚ → ℚ} {d : ℤ}

/-- One fixed twist. The finite label remembers torsion and the signs
of lattice coordinates. The bound is the coordinatewise consequence
of positive definiteness of the height pairing. -/
structure MordellWeil (f : ℚ → ℚ) (d : ℤ) where
  rank : ℕ
  tags : ℕ
  label : ℚ → ℚ → Fin tags
  index : ℚ → ℚ → Fin rank → ℕ
  determine : ∀ x y x' y' : ℚ, y ≠ 0 → y' ≠ 0 →
    (d:ℚ) * y^2 = f x → (d:ℚ) * y'^2 = f x' →
    label x y = label x' y' → index x y = index x' y' → x = x' ∧ y = y'
  slope : ℝ
  cost : ℝ
  positive : 0 < slope
  nonneg : 0 ≤ cost
  quadratic : ∀ x y : ℚ, y ≠ 0 → (d:ℚ) * y^2 = f x →
    ∀ i, slope * (index x y i : ℝ)^2 ≤ log (naive x) + cost

namespace MordellWeil

variable (M : MordellWeil f d)

def boxConstant : ℝ := (1 + M.cost + M.slope) / M.slope

theorem bound {x y : ℚ} (hy : y ≠ 0) (he : (d:ℚ)*y^2 = f x) (i : Fin M.rank)
    {b : ℝ} (hb : 0 ≤ b) (hx : log (naive x) ≤ b) :
    (M.index x y i : ℝ) ≤ M.boxConstant * (b+1) := by
  have hs := M.positive
  have hc := M.nonneg
  unfold boxConstant
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  have hsq := mul_le_mul_of_nonneg_left
    (sq_nonneg ((M.index x y i : ℝ) - 1/2)) hs.le
  linarith only [hsq, M.quadratic x y hy he i, hx, mul_nonneg hc hb,
    mul_nonneg hs.le hb, hs]

def encode (p : Points f I) : Fin (Fintype.card (Option I → Fin M.tags)) ×
    (Fin (Fintype.card (Option I × Fin M.rank)) → ℕ) :=
  (Fintype.equivFin _ (fun i ↦ M.label (p.x i) (p.y i)), fun j ↦
    let k := (Fintype.equivFin (Option I × Fin M.rank)).symm j
    M.index (p.x k.1) (p.y k.1) k.2)

theorem inj : Set.InjOn M.encode {p : Points f I | p.d = d} := by
  intro p hp q hq he
  change p.d = d at hp
  change q.d = d at hq
  obtain ⟨ht, hi⟩ := Prod.mk.inj he
  have ht' := (Fintype.equivFin (Option I → Fin M.tags)).injective ht
  have hok (i : Option I) : p.x i = q.x i ∧ p.y i = q.y i := by
    refine M.determine _ _ _ _ (p.nz i) (q.nz i) ?_ ?_ (congrFun ht' i) ?_
    · exact hp ▸ p.on_twist i
    · exact hq ▸ q.on_twist i
    · funext j
      have hj := congrFun hi (Fintype.equivFin _ (i,j))
      simpa only [Equiv.symm_apply_apply] using hj
  exact Points.ext (Eq.trans hp (Eq.symm hq)) (funext fun i ↦ (hok i).1)
    (funext fun i ↦ (hok i).2)

def tuples (I : Type*) [Fintype I] : LatticeCode Within {p : Points f I | p.d = d} where
  rank := Fintype.card (Option I × Fin M.rank)
  tags := Fintype.card (Option I → Fin M.tags)
  code := M.encode
  injective := M.inj
  A := M.boxConstant
  pos := by
    have hs := M.positive
    have hc := M.nonneg
    unfold boxConstant
    positivity
  bound b hb p hp h j := by
    change p.d = d at hp
    let k := (Fintype.equivFin (Option I × Fin M.rank)).symm j
    exact M.bound (p.nz k.1) (hp ▸ p.on_twist k.1) k.2 hb (h k.1)

end MordellWeil

theorem fixedTwists_of_mordellWeil (I : Type*) [Fintype I]
    (h : ∀ d : ℤ, Squarefree d → Nonempty (MordellWeil f d)) : FixedTwists f I := by
  intro d
  by_cases hd : Squarefree d
  · obtain ⟨M⟩ := h d hd
    exact ⟨M.tuples I⟩
  · have hnot (p : Points f I) (hp : p.d = d) : False := hd (hp ▸ p.squarefree)
    exact ⟨⟨0, 1, fun _ ↦ (0, fun _ ↦ 0),
      fun p hp ↦ (hnot p hp).elim, 1, one_pos, fun _ _ p hp ↦ (hnot p hp).elim⟩⟩

end BeyondBox.TwistKummer
