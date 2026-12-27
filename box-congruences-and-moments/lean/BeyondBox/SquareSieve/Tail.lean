module

public import BeyondBox.SquareSieve.Survivors
public import BeyondBox.SquareTail.Conditions

/-!
# Verifying all large-exception hypotheses on the actual sifted quadruples
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareTail

/-- The domain for the large-square comparison is fixed before choosing
the height or any of the three auxiliary primes. -/
def domain (S : Samples) (P a : ℕ) (H : ℝ) (x : Triple) : Prop :=
  fixed P a x ∧ ∃ q : ℕ, x ∈ S H q

variable {H κ δ : ℝ} {q : ℕ} {x : Triple}

theorem factors (hq : Qrange H κ q) (hs : Separated H κ) :
    Factors (H ^ (3 / 8 : ℝ)) q := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hq
  obtain ⟨h₁,h₂⟩ := hs.order ha hb hc
  have h₃ := h₁.trans h₂
  refine ⟨a,b,c,rfl,ha.1,hb.1,hc.1,h₁.ne',h₂.ne,h₃.ne,?_,hb.2.2.1,?_⟩
  · exact hb.2.2.1.trans (by exact_mod_cast h₁.le)
  · exact hb.2.2.1.trans (by exact_mod_cast h₃.le)

theorem Raw.boundary (hr : Raw H q x) (hh : 0 < H) :
    SquareTail.boundary x ≠ 0 ∧
      ((SquareTail.boundary x).natAbs : ℝ) ≤ 14400 * H ^ 10 := by
  have hpos : 0 < -R x.1 x.2.1 x.2.2 := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < 7000 * H ^ 9) hr.branch_lo
  have hneg : R x.1 x.2.1 x.2.2 < 0 := neg_pos.mp hpos
  have he : ((R x.1 x.2.1 x.2.2).natAbs : ℝ) =
      ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs,abs_of_neg hneg]
  unfold SquareTail.boundary value
  refine ⟨mul_ne_zero hr.d_pos.ne' hneg.ne,?_⟩
  rw [Int.natAbs_mul,Nat.cast_mul,he]
  calc
    _ ≤ (2 * H) * (7200 * H ^ 9) := mul_le_mul hr.d_size hr.branch_hi
      (by exact_mod_cast hpos.le) (by positivity)
    _ = _ := by ring

theorem Raw.conditions (hr : Raw H q x) (hh : 0 < H) (hq : Qrange H κ q)
    (hs : Separated H κ)
    (he : ∃ p : ℕ, p.Prime ∧ H ^ δ < p ∧ extra p q x) :
    Conditions H κ δ (3 / 8) 14400 q x := by
  obtain ⟨h₁,h₂⟩ := hq.bounds hh
  obtain ⟨h₃,h₄⟩ := hr.boundary hh
  have hm := Real.rpow_pos_of_pos hh κ
  refine ⟨⟨h₃,hq.squarefree hs,hr.divides,hr.unit_q⟩,?_,?_,?_,h₄,?_,?_,factors hq hs,he⟩
  · linarith [hr.d_size]
  · linarith [hr.u_size]
  · linarith [hr.v_size,pow_pos hh 3]
  · linarith
  · linarith

theorem largeBad_conditions {S : Samples} {w : Weight} (hw : Weighted S w κ)
    (hk : 5 / 4 < κ) (P a : ℕ) (δ : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ z ∈ largeBad S P a κ δ H,
      domain S P a H z.2 ∧ Conditions H κ δ (3 / 8) 14400 z.1 z.2 := by
  filter_upwards [hw,separated hk,eventually_gt_atTop (0 : ℝ)] with H hw' hs hh
  intro z hz
  obtain ⟨hu,he⟩ := mem_filter.mp hz
  obtain ⟨hQ,hret⟩ := mem_pack.mp hu
  obtain ⟨hx,hfix,_⟩ := mem_filter.mp hret
  have hq := (mem_prescribed hh).mp hQ
  exact ⟨⟨hfix,z.1,hx⟩,(hw' _ hq _ hx).1.conditions hh hq hs he⟩

end BeyondBox.SquareSieve
