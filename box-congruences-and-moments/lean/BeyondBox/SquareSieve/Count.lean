module

public import BeyondBox.SquareSieve.Primes
public import BeyondBox.SquareSieve.Small
public import BeyondBox.SquareSieve.Scale

/-!
# From a power saving in each residue to a uniform sieve input
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

/-- A finite support for each family of prescribed squares. -/
abbrev Samples := ℝ → ℕ → Finset Triple
abbrev Weight := ℝ → Triple → ℝ

def mass (c H : ℝ) (q m : ℕ) : ℝ := c * H ^ 5 / ((q : ℝ) ^ 2 * (m : ℝ) ^ 3)

def row (S : Samples) (w : Weight) (H : ℝ) (q m : ℕ) (r : Residue m) : ℝ :=
  ∑ x ∈ S H q with residue m x = r, w H x

/-- The uniform per-class error in the D05 congruence count. -/
def ClassEstimate (S : Samples) (w : Weight) (κ l c : ℝ) : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ H : ℝ in atTop,
    ∀ q, Qrange H κ q → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ H ^ l → m.Coprime q →
      ∀ r : Residue m, |row S w H q m r - mass c H q m| ≤ mass (C * H ^ (-η)) H q m

/-- A factor two on either side is ample for the sieve. -/
def Uniform (S : Samples) (w : Weight) (κ l c H : ℝ) : Prop :=
  ∀ q, Qrange H κ q → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ H ^ l → m.Coprime q →
    ∀ r : Residue m, mass c H q m / 2 ≤ row S w H q m r ∧
      row S w H q m r ≤ 2 * mass c H q m

theorem ClassEstimate.uniform {S : Samples} {w : Weight} {κ l c : ℝ}
    (h : ClassEstimate S w κ l c) (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, Uniform S w κ l c H := by
  obtain ⟨C, η, hC, hη, h⟩ := h
  have he := (tendsto_rpow_neg_atTop hη).eventually
    (gt_mem_nhds (show 0 < c / 2 / C by positivity))
  filter_upwards [h, he, eventually_gt_atTop (0 : ℝ)] with H hH hη' hp
  intro q hq m hm hlu hmq r
  have hu : C * H ^ (-η) ≤ c / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hη' |>.le
  have hcost : mass (C * H ^ (-η)) H q m ≤ mass c H q m / 2 := by
    calc
      _ ≤ mass (c / 2) H q m := by unfold mass; gcongr
      _ = _ := by unfold mass; ring
  have hn : 0 ≤ mass c H q m := by unfold mass; positivity
  obtain ⟨ha, hb⟩ := abs_le.mp ((hH q hq m hm hlu hmq r).trans hcost)
  constructor <;> linarith

def small (P : ℕ) (H δ : ℝ) : Finset ℕ :=
  (range (⌊H ^ δ⌋₊ + 1)).filter (fun p => p.Prime ∧ P < p)

theorem mem_small {P p : ℕ} {H δ : ℝ} (hp : 0 < H) :
    p ∈ small P H δ ↔ (p : ℝ) ≤ H ^ δ ∧ p.Prime ∧ P < p := by
  simp only [small, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff
    (Real.rpow_pos_of_pos hp δ).le]

theorem size_modulus {H l δ : ℝ} (hH : 1 < H) (hl : δ < l / 3)
    {M p : ℕ} (hm : (M : ℝ) ≤ H ^ δ) (hp : (p : ℝ) ≤ H ^ δ) :
    ((M * p ^ 2 : ℕ) : ℝ) ≤ H ^ l := by
  have hh : 0 < H := by linarith
  push_cast
  calc
    _ ≤ H ^ δ * (H ^ δ) ^ 2 := by gcongr
    _ = H ^ (δ + (δ + δ)) := by rw [sq, ← Real.rpow_add hh, ← Real.rpow_add hh]
    _ ≤ H ^ l := Real.rpow_le_rpow_of_exponent_le hH.le (by linarith)

theorem mass_product (c H : ℝ) (q m p : ℕ) :
    2 * mass c H q (m * p ^ 2) = 2 * mass c H q m / (p : ℝ) ^ 6 := by
  unfold mass
  push_cast
  ring

def retained (S : Samples) (P a : ℕ) (H δ : ℝ) (q : ℕ) : Finset Triple :=
  (S H q).filter fun x => fixed P a x ∧ ∀ p ∈ small P H δ, ¬ SquareTail.extra p q x

end BeyondBox.SquareSieve
