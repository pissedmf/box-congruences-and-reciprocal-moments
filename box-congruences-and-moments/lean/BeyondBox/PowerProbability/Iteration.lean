module

public import BeyondBox.PowerProbability.BlockProbability

/-!
# Iterating the loss from a prime-power block
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

/-- The available integers in the multiplicative window `(Y/r, Y]`. -/
def available (S : Set ℕ) (r : ℕ) (Y : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ Supported S n ∧ (n : ℝ) ≤ Y ∧ Y < (n : ℝ) * r

def miss (S : Set ℕ) (r : ℕ) (Y : ℝ) (γ : UnitAddCircle) (u : ℝ) :
    Set UnitAddCircle := {x | ∀ n, available S r Y n → u ≤ dist (n • x) γ}

theorem miss_closed (S : Set ℕ) (r : ℕ) (Y : ℝ) (γ : UnitAddCircle) (u : ℝ) :
    IsClosed (miss S r Y γ u) := by
  unfold miss
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_nsmul n).dist continuous_const)

theorem support_power {S : Set ℕ} {n : ℕ} (hs : Supported S n) (j : ℕ) :
    Supported S (n^j) := by
  induction j with
  | zero => simpa only [pow_zero] using (supported_one (S := S))
  | succ j ih => rw [pow_succ]; exact supported_mul ih hs

variable {S : Set ℕ} {s : Finset ℕ} {r D L : ℕ} {Y u : ℝ} (γ : UnitAddCircle)

private theorem miss_pull {q : ℕ} (hq : 0 < q) (hqS : Supported S q) :
    miss S r Y γ u ⊆ pull q (miss S r (Y / q) γ u) := by
  intro x hx n hn
  obtain ⟨hn, hs, hY, hY'⟩ := hn
  have hq' : (0 : ℝ) < q := by positivity
  rw [← mul_smul]
  apply hx (n * q)
  refine ⟨Nat.mul_pos hn hq, supported_mul hs hqS, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (le_div_iff₀ hq').mp hY
  · rw [Nat.cast_mul, mul_right_comm]
    exact (div_lt_iff₀ hq').mp hY'

private theorem pull_avoid {a : ℕ} {t : Finset ℕ}
    (ht : ∀ n ∈ t, available S r Y (n * a)) :
    miss S r Y γ u ⊆ (pull a (hits t γ u))ᶜ := by
  intro x hx h
  obtain ⟨n, hn, hd⟩ := hits_mem.mp (mem_pull.mp h)
  rw [← mul_smul] at hd
  exact (hx _ (ht _ hn)).not_gt hd

private theorem lose_gain {q a : ℕ} (hq : 0 < q) {E A B : Set UnitAddCircle}
    (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hB : B ⊆ pull q E) (hB' : B ⊆ (pull a A)ᶜ)
    {c : ℝ} (hc : c * volume.real E ≤ volume.real (pull a A ∩ pull q E)) :
    volume.real B ≤ (1 - c) * volume.real E := by
  have h := measureReal_mono (show B ⊆ pull q E \ pull a A from
    fun _ hx => ⟨hB hx, hB' hx⟩) (μ := volume) (measure_ne_top _ _)
  have he := measureReal_sdiff_add_inter (s := pull q E) (μ := volume) (pull_meas a hA)
  rw [Set.inter_comm, pull_vol hq hE] at he
  linarith

variable (hs : ∀ p ∈ s, Nat.Prime p) (hr : Nat.Prime r) (hr' : r ∉ s)
    (hD : 1 < D) (hDS : Supported (↑(insert r s) : Set ℕ) D)
    (hc : Nat.Coprime r D) (hmesh : 2 * r * (∏ p ∈ s, p) * 2^s.card ≤ D)
    (hL : 0 < L) (hu : 0 < u) (hu' : u ≤ 1) (hsize : 1 ≤ (L : ℝ)^s.card * u)

include hs hr hr' hD hDS hc hmesh hL hu hu' hsize

theorem miss_step (hY : (D : ℝ)^L ≤ Y) :
    volume.real (miss (insert r s : Finset ℕ) r Y γ u) ≤
      (1 - gain (insert r s)) * volume.real (miss (insert r s : Finset ℕ) r
        (Y / (D : ℝ)^L) γ u) := by
  have hq : 0 < D^L := pow_pos (Nat.zero_lt_of_lt hD) _
  have hm := mesh_bound hr hL hmesh
  have hP : (∏ p ∈ s, p)^L ≤ D^L := by
    have hP' : (∏ p ∈ s, p) ≤ D := by
      refine le_trans ?_ hmesh
      exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) hr.pos)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    exact Nat.pow_le_pow_left hP' _
  obtain ⟨b, t, ht, hw⟩ := fill_cube (L := L) hs hr hr'
    ((by exact_mod_cast hP : ((∏ p ∈ s, p) : ℕ)^L ≤ (D : ℝ)^L).trans hY)
  have hat : ∀ n ∈ t, available (insert r s : Finset ℕ) r Y (n * r ^ b) := by
    intro n hn
    obtain ⟨hn, hnS, _, h₁, h₂⟩ := hw n hn
    refine ⟨Nat.mul_pos hn (pow_pos hr.pos _),
      supported_mul hnS (support_pow hr (mem_insert_self _ _) b), ?_⟩
    rw [Nat.cast_mul]
    exact ⟨h₁, h₂⟩
  rw [← Nat.cast_pow]
  refine lose_gain hq (miss_closed _ _ _ _ _).measurableSet (hits_meas t γ u)
    (miss_pull γ hq (support_power hDS _)) (pull_avoid γ hat) ?_
  have hs' : ∀ p ∈ insert r s, Nat.Prime p := by
    intro p hp
    exact (mem_insert.mp hp).elim (fun e => e.symm ▸ hr) (hs _)
  refine block_hit_tail hs' (fun n hn => ⟨(hw n hn).1, (hw n hn).2.1⟩) γ hu hu'
    (by simpa only [ht, Nat.cast_pow] using hsize) hq
    ((hc.pow_left b).pow_right L) ?_ (miss_closed _ _ _ _ _).measurableSet
  intro n hn
  have hnm : 2 * n * L^s.card ≤ D^L := (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (hw _ hn).2.2.1)).trans hm
  have hnm' : 2 * (n : ℝ) * (L : ℝ)^s.card ≤ ↑(D^L) := by exact_mod_cast hnm
  calc
    _ ≤ 2 * (n : ℝ) * ((L : ℝ)^s.card * u) := le_mul_of_one_le_right (by positivity) hsize
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hnm' hu.le

/-- Each step reduces both the height and the mass. -/
theorem miss_many {J : ℕ} (hY : ((D : ℝ)^L)^J ≤ Y) :
    volume.real (miss (insert r s : Finset ℕ) r Y γ u) ≤
      (1 - gain (insert r s)) ^ J := by
  have hd : 1 < (D : ℝ) := by exact_mod_cast hD
  have hq : 1 < (D : ℝ)^L := one_lt_pow₀ hd hL.ne'
  induction J generalizing Y with
  | zero =>
    rw [pow_zero]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq real_univ
  | succ J ih =>
    have hY' := (le_self_pow₀ hq.le (Nat.succ_ne_zero J)).trans hY
    refine (miss_step γ hs hr hr' hD hDS hc hmesh hL hu hu' hsize hY').trans ?_
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left (ih ?_) (sub_nonneg.mpr (gain_le _))
    rw [le_div_iff₀ (zero_lt_one.trans hq), ← pow_succ]
    exact hY

end BeyondBox.PowerProbability
