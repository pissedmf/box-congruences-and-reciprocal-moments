module

public import BeyondBox.TwistLogTest.Base

/-!
# One square divisor per linear factor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- Choice of a new square part, after assigning a product d of earlier ones. -/
def slot (W Y d : ℕ) : Finset ℕ :=
  (pool W Y).filter fun m => loss m ≤ 1 / 40 ∧ m.Coprime d

lemma slot_spec {W Y d m : ℕ} (hm : m ∈ slot W Y d) :
    0 < m ∧ m ≤ Y ∧ m.Coprime W ∧ loss m ≤ 1 / 40 ∧ m.Coprime d := by
  simpa only [slot, mem_filter, mem_pool, and_assoc] using hm

theorem common_mass_le {d : ℕ} (hd : 0 < d) (W Y : ℕ) :
    ∑ m ∈ pool W Y with ¬m.Coprime d, wt m ≤ loss d * ∑ m ∈ pool W Y, wt m := by
  let bad := fun p : ℕ => (pool W Y).filter (p ∣ ·)
  refine (sum_cover_le (t := d.primeFactors) bad wt wt_nonneg ?_).trans ?_
  · intro m hm
    obtain ⟨hm', hc⟩ := mem_filter.mp hm
    obtain ⟨p, hp, hpm, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩, mem_filter.mpr ⟨hm', hpm⟩⟩
  · unfold loss
    rw [sum_mul]
    exact sum_le_sum fun _ hp => pool_multiples_le (Nat.mem_primeFactors.mp hp).1.pos W Y

theorem slot_mass {W d : ℕ} (hW : SmallMod W) {y : ℕ}
    (hd : 0 < d) (hl : loss d ≤ 3/40) :
    Real.log (y + 1 : ℕ) / (2 * W) ≤ ∑ m ∈ slot W (W*y) d, wt m := by
  let s := pool W (W*y)
  have h0 := pool_lower hW.pos y
  have h1 := pool_loss_le hW (W*y)
  have h2 := (common_mass_le hd W (W*y)).trans (mul_le_mul_of_nonneg_right hl
    (sum_nonneg fun _ _ => wt_nonneg _))
  have h3 : ∑ m ∈ s, wt m ≤ ∑ m ∈ slot W (W*y) d, wt m +
      40 * ∑ m ∈ s, wt m * loss m + ∑ m ∈ s with ¬m.Coprime d, wt m := by
    unfold slot
    change _ ≤ (∑ m ∈ s with loss m ≤ 1 / 40 ∧ m.Coprime d, wt m) + _ + _
    rw [sum_filter, sum_filter, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    have hw := wt_nonneg m
    have hl0 : 0 ≤ loss m := sum_nonneg fun _ _ => wt_nonneg _
    have hpos := mul_nonneg hw hl0
    by_cases hc : m.Coprime d
    · by_cases ht : loss m ≤ 1/40
      · rw [ite_eq_left ⟨ht, hc⟩, ite_eq_right (not_not.mpr hc)]
        linarith
      · rw [ite_eq_right (fun h => ht h.1), ite_eq_right (not_not.mpr hc)]
        linarith [mul_le_mul_of_nonneg_left (le_of_not_ge ht) hw]
    · rw [ite_eq_right (fun h => hc h.2), ite_eq_left hc]
      linarith
  rw [show Real.log (y + 1 : ℕ) / (2 * W) = (Real.log (y + 1 : ℕ) / W) / 2 by ring]
  unfold s at h3
  linarith [show 0 ≤ ∑ m ∈ pool W (W*y), wt m from sum_nonneg fun _ _ => wt_nonneg _]

/-- Finite dependent Cartesian product in ordinary pair coordinates. -/
def bundle {α β : Type*} (s : Finset α) (t : α → Finset β) : Finset (α × β) :=
  s.biUnion fun a => (t a).image (a, ·)

lemma mem_bundle {α β : Type*} {s : Finset α} {t : α → Finset β} {z : α × β} :
    z ∈ bundle s t ↔ z.1 ∈ s ∧ z.2 ∈ t z.1 := by
  rcases z with ⟨a,b⟩
  simp [bundle]

lemma sum_bundle {α β : Type*} {R : Type*} [AddCommMonoid R] (s : Finset α)
    (t : α → Finset β) (w : α × β → R) :
    ∑ z ∈ bundle s t, w z = ∑ a ∈ s, ∑ b ∈ t a, w (a,b) := by
  unfold bundle
  rw [sum_biUnion]
  · exact sum_congr rfl fun a _ => sum_image
      (fun b _ c _ h => congrArg Prod.snd h)
  · intro a _ b _ hab
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, hy⟩ := mem_image.mp hz'
    exact hab (congrArg Prod.fst hy.symm)



abbrev Quad := ℕ × ℕ × ℕ × ℕ

def modulus (v : Quad) := v.1 * v.2.1 * v.2.2.1 * v.2.2.2

def packs (W Y : ℕ) : Finset Quad :=
  bundle (slot W Y 1) fun r =>
    bundle (slot W Y r) fun s =>
      bundle (slot W Y (r*s)) fun t => slot W Y (r*s*t)

theorem packs_mass {W y : ℕ} (hW : SmallMod W) :
    (Real.log (y + 1 : ℕ) / (2 * W)) ^ 4 ≤
      ∑ v ∈ packs W (W*y), wt (modulus v) := by
  let L := Real.log (y + 1 : ℕ) / (2 * W)
  have hl : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos y))
    (by positivity)
  have hbase := slot_mass hW (y := y) (d := 1) (by decide) (by rw [loss_one]; norm_num)
  have ht (d : ℕ) (hd : 0 < d) (he : loss d ≤ 3/40) :
      wt d * L ≤ ∑ k ∈ slot W (W*y) d, wt (d*k) := by
    simp_rw [wt_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (slot_mass hW hd he) (wt_nonneg d)
  have haux {s : Finset ℕ} {f g : ℕ → ℝ} {A B : ℝ} (hb : 0 ≤ B)
      (ha : A ≤ ∑ i ∈ s, f i) (h : ∀ i ∈ s, f i * B ≤ g i) :
      A * B ≤ ∑ i ∈ s, g i := by
    apply (mul_le_mul_of_nonneg_right ha hb).trans
    rw [sum_mul]
    exact sum_le_sum h
  unfold packs modulus
  simp only [sum_bundle]
  change L ^ 4 ≤ _
  rw [show L^4 = L * L^3 by ring]
  refine haux (pow_nonneg hl 3) hbase fun r hr => ?_
  obtain ⟨hr0, _, _, hre, _⟩ := slot_spec hr
  rw [show wt r * L^3 = (wt r * L) * L^2 by ring]
  refine haux (pow_nonneg hl 2) (ht r hr0 (by linarith)) fun s hs => ?_
  obtain ⟨hs0, _, _, hse, _⟩ := slot_spec hs
  have hrs := loss_mul hr0 hs0
  rw [show wt (r*s) * L^2 = (wt (r*s) * L) * L by ring]
  refine haux hl (ht (r*s) (by positivity) (by linarith)) fun t htm => ?_
  obtain ⟨ht0, _, _, hte, _⟩ := slot_spec htm
  exact ht (r*s*t) (by positivity) (by linarith [loss_mul (Nat.mul_pos hr0 hs0) ht0])

theorem pack_spec {W Y r s t z : ℕ} (hv : (r,s,t,z) ∈ packs W Y) :
    r ∈ slot W Y 1 ∧ s ∈ slot W Y r ∧ t ∈ slot W Y (r*s) ∧ z ∈ slot W Y (r*s*t) := by
  simpa only [packs, mem_bundle] using hv

structure Pack (W Y : ℕ) (v : Quad) : Prop where
  factors_pos : 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2
  pairwise : v.1.Coprime v.2.1 ∧
    (v.1 * v.2.1).Coprime v.2.2.1 ∧ (v.1 * v.2.1 * v.2.2.1).Coprime v.2.2.2
  pos : 0 < modulus v
  bound : modulus v ≤ Y ^ 4
  cop : (modulus v).Coprime W
  spread : loss (modulus v) ≤ 1 / 10

theorem pack_properties {W Y : ℕ} {v : Quad} (hv : v ∈ packs W Y) : Pack W Y v := by
  rcases v with ⟨r,s,t,z⟩
  obtain ⟨hr,hs,ht,hz⟩ := pack_spec hv
  obtain ⟨hr0,hrY,hrW,hrl,_⟩ := slot_spec hr
  obtain ⟨hs0,hsY,hsW,hsl,hsc⟩ := slot_spec hs
  obtain ⟨ht0,htY,htW,htl,htc⟩ := slot_spec ht
  obtain ⟨hz0,hzY,hzW,hzl,hzc⟩ := slot_spec hz
  refine ⟨⟨hr0,hs0,ht0,hz0⟩, ⟨hsc.symm,htc.symm,hzc.symm⟩, ?_, ?_, ?_, ?_⟩
  · simp only [modulus]; positivity
  · simp only [modulus]
    rw [show Y^4 = Y*Y*Y*Y by ring]
    gcongr
  · exact ((hrW.mul_left hsW).mul_left htW).mul_left hzW
  · simp only [modulus]
    linarith [loss_mul hr0 hs0, loss_mul (Nat.mul_pos hr0 hs0) ht0,
      loss_mul (Nat.mul_pos (Nat.mul_pos hr0 hs0) ht0) hz0]


end BeyondBox.TwistLogTest
