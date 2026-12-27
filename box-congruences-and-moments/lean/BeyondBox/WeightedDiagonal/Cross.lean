module

public import BeyondBox.WeightedDiagonal.Squares
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large primes meeting the short-coordinate divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter
variable {ι β : Type*} {k : ℕ} {H δ A B D : ℝ}

/-- The product of the distinct prime-ideal norms divides the nonzero
absolute norm of the binary form. This gives a bound independent of H. -/
theorem support_count (q : ι → ℕ) (E : Finset ι)
    (hH : 1 < H) (hδ : 0 < δ) (hq : ∀ i, 1 ≤ q i)
    (hprod : (∏ i ∈ E, (q i : ℝ)) ≤ H^D) :
    (((E.filter fun i => H^δ < (q i : ℝ)).card : ℝ)) ≤ D/δ := by
  let T := E.filter fun i => H^δ < (q i : ℝ)
  have hp : 0 < H := by linarith
  have h₁ : (H^δ)^T.card ≤ H^D := by
    refine le_trans ?_ hprod
    rw [← prod_const]
    refine (prod_le_prod₀ (fun _ _ => by positivity)
      (fun i h => (mem_filter.mp h).2.le)).trans ?_
    exact prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
      (fun i _ => by positivity) (fun i _ _ => by exact_mod_cast hq i)
  have h := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Real.log_rpow hp,Real.log_rpow hp,← mul_assoc] at h
  exact (le_div_iff₀ hδ).mpr (le_of_mul_le_mul_right h (Real.log_pos hH))

def Crossing (base : Point k → β) (E : β → Finset ι) (q : ι → ℕ)
    (hit : ι → Point k → Prop) (δ H : ℝ) (x : Point k) : Prop :=
  ∃ i ∈ E (base x), H^δ < (q i : ℝ) ∧ hit i x

theorem crossing_bound (S : Finset (Point k)) (base : Point k → β)
    (E : β → Finset ι) (q : ι → ℕ) (hit : ι → Point k → Prop)
    (hH : 1 < H) (hδ : 0 < δ) (hA : 0 < A) (hd : 0 < D)
    (hq : ∀ i, 1 ≤ q i) (hb : ((S.image base).card : ℝ) ≤ B * H^(2*k))
    (hp : ∀ b ∈ S.image base, (∏ i ∈ E b, (q i : ℝ)) ≤ H^D)
    (hpack : ∀ b ∈ S.image base, ∀ i ∈ E b, H^δ < (q i : ℝ) →
      ((S.filter fun x => base x = b ∧ hit i x).card : ℝ) ≤
        A * (1 + H^(3*k) / q i)) :
    ((S.filter (Crossing base E q hit δ H)).card : ℝ) ≤
      (B * H^(2*k)) * (D/δ * (A * (1 + H^(3*k) / H^δ))) := by
  have hh : 0 < H := by linarith
  let I (b : β) := (E b).filter fun i => H^δ < (q i : ℝ)
  let R (b : β) (i : ι) := S.filter fun x => base x = b ∧ hit i x
  let U (b : β) := (I b).biUnion (R b)
  have hu : S.filter (Crossing base E q hit δ H) ⊆ (S.image base).biUnion U := by
    intro x hx
    obtain ⟨hs,i,hi,hq',hh'⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨base x,mem_image_of_mem _ hs,mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨hi,hq'⟩,mem_filter.mpr ⟨hs,rfl,hh'⟩⟩⟩
  have hm (b : β) (h : b ∈ S.image base) :
      ((U b).card : ℝ) ≤ D/δ * (A * (1 + H^(3*k) / H^δ)) := by
    calc
      _ ≤ ∑ i ∈ I b, ((R b i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _ ∈ I b, A * (1 + H^(3*k) / H^δ) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi,hq'⟩ := mem_filter.mp hi
        refine (hpack b h i hi hq').trans ?_
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hq'.le) _) hA.le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (support_count q (E b) hH hδ hq (hp b h))
          (by positivity)
  calc
    _ ≤ ∑ b ∈ S.image base, ((U b).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ S.image base, D/δ * (A * (1 + H^(3*k) / H^δ)) := sum_le_sum hm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem crossing_sparse (hk : 1 ≤ k) (S : ℝ → Finset (Point k)) (base : Point k → β)
    (E : β → Finset ι) (q : ι → ℕ) (hit : ι → Point k → Prop)
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hd : 0 < D)
    (hq : ∀ i, 1 ≤ q i)
    (hb : ∀ᶠ H : ℝ in atTop, (((S H).image base).card : ℝ) ≤ B * H^(2*k))
    (hp : ∀ᶠ H : ℝ in atTop, ∀ b ∈ (S H).image base, (∏ i ∈ E b, (q i : ℝ)) ≤ H^D)
    (hpack : ∀ᶠ H : ℝ in atTop, ∀ b ∈ (S H).image base, ∀ i ∈ E b, H^δ < (q i : ℝ) →
      (((S H).filter fun x => base x = b ∧ hit i x).card : ℝ) ≤
        A * (1 + H^(3*k) / q i)) :
    Sparse k (fun H => (S H).filter (Crossing base E q hit δ H)) := by
  intro c hc
  let M := B * (D/δ) * A
  have hm : 0 < M := by unfold M; positivity
  have ht : Tendsto (fun H : ℝ => H^(3*k)) atTop atTop :=
    tendsto_pow_atTop (by omega)
  filter_upwards [hb,hp,hpack,eventually_gt_atTop (1 : ℝ),
    ht.eventually (eventually_gt_atTop (2*M/c)),
    (tendsto_rpow_atTop hδ).eventually (eventually_gt_atTop (2*M/c))]
    with H h₁ h₂ h₃ hH h₄ h₅
  have hh : 0 < H := by linarith
  have ha : M < (c/2) * H^(3*k) := by linarith [(div_lt_iff₀ hc).mp h₄]
  have ha' : M / H^δ < c/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hc).mp h₅]
  refine (crossing_bound (S H) base E q hit hH hδ hA hd hq h₁ h₂ h₃).trans_lt ?_
  calc
    _ = H^(2*k) * (M + (M/H^δ)*H^(3*k)) := by unfold M; ring
    _ < H^(2*k) * ((c/2)*H^(3*k) + (c/2)*H^(3*k)) := by gcongr
    _ = c * H^(5*k) := by rw [show 5*k = 2*k + 3*k by omega, pow_add]; ring

end BeyondBox.WeightedDiagonal
