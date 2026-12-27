module

public import BeyondBox.LocalAssembly.Synthesis
public import BeyondBox.LocalTitchmarsh.Balanced

/-!
# The ordered balanced triple with modulus and shift one
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh Real Filter

theorem Block.whole {ι : Type*} [Fintype ι] [Nonempty ι] {X k : ℕ} {I : ι → Segment}
    {M α : ι → ℝ} {D L η ρ δ : ℝ} {s : ℤ}
    {z : Setup 1 X I M α s D L ρ η} (h : Block z k δ) :
    |(∑ x ∈ grid I, mangoldtValue s (place 1 x)) - mainMass s 1 I| ≤
      (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
        (realVolume I * primaryRate (k+1) α ρ η L) := by
  let J : Subboxes I := ⟨I, fun _ => Set.Subset.rfl⟩
  let g (_ : ℕ) := J
  have ht := budget_count (τ := Unit) (K := fun _ => z.observation k false g)
    (J := fun _ => z.observation k true g) (m := fun t : State 1 I => t.val none)
    (box := fun _ t => inside I (sides t.val))
    (label := mark (primesThrough L ρ)) (T := fun q _ => mainMass s q I)
    (fun _ => h.observations g) (fun _ => z.decode k g)
    (fun _ hq _ => (h.columns.mass hq J).trans h.price)
  have hq : 1 ∈ Ico 1 (2 * 1 : ℕ) := by decide
  have he : Ico 1 (2 * 1 : ℕ) = {1} := by decide
  rw [he, sum_singleton, ciSup_const, Nat.cast_one, one_mul] at ht
  unfold μ at ht
  rw [sum_at_modulus (ambient_cover hq J)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith)
    (mul_nonneg z.volume_pos.le (rate_mem _ _ _ _ _).1))

/-- Lines 1748--1750 with the stated external estimates only. -/
theorem balanced (H : Inputs 1) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ hy : 0 < Y,
      |(∑ x ∈ grid (balancedBox Y hy), mangoldtValue 1 (place 1 x)) -
        Y^3 * series 3 1 1| ≤ c * Y^3 * (log Y) ^ (-(3:ℝ)/2 + ε) := by
  let a (_ : Fin 3) : ℝ := 1/2
  have hp : ∀ i, (0:ℝ) < a i := fun _ => by unfold a; norm_num
  obtain ⟨η,hη,hη',hl,hε⟩ := choose_margin hp he
  obtain ⟨k,h⟩ := uniform H one_ne_zero 0 le_rfl hη hη' (le_refl 0) hl (fun _ => le_rfl)
  obtain ⟨b,hb,ht⟩ := rate_saving 1 (Nat.succ_pos k) le_rfl hη (by linarith) hl
    (fun _ => le_rfl) hε
  have heq : -(∑ i, a i) + Fintype.card (Fin 3) * (0:ℝ) + ε = -(3:ℝ)/2 + ε := by
    simp [a]
    ring
  rw [heq] at ht
  refine ⟨b * (3:ℝ) ^ (-(3:ℝ)/2 + ε), by positivity, ?_⟩
  have hL : Tendsto (fun Y : ℝ => log (Y ^ 3)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))
  filter_upwards [hL.eventually h, hL.eventually ht, tendsto_log_atTop.eventually_ge_atTop 3,
    eventually_ge_atTop (1:ℝ)] with Y hY hh hlog h₁
  intro hy
  obtain ⟨_, hx⟩ := hY
  obtain ⟨z, hz⟩ := hx (balanced_sizes hy hlog) (by simp [scale])
  have hu := hz.whole
  rw [mainMass, balanced_volume, Fintype.card_fin] at hu
  refine hu.trans ((hh (Y^3) (by positivity)).trans_eq ?_)
  rw [log_pow, Nat.cast_ofNat, mul_rpow (by norm_num : (0:ℝ) ≤ 3) (log_nonneg h₁)]
  ring

end BeyondBox.LocalAssembly
