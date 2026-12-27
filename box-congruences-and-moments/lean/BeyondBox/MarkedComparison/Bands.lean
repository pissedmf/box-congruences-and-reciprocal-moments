module

public import BeyondBox.MarkedComparison.Search
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import BeyondBox.MarkedComparison.Inputs

/-!
# Dyadic alignment for both primary and reserve bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

def dyadicBand (Y j : ℕ) :=
  (Icc 1 Y).filter fun p : ℕ => p.Prime ∧ (2 : ℝ)^j < log p ∧ log p ≤ 2^(j+1)

def hughesBand (Y : ℕ) (v : ℝ) (r : ℕ) :=
  (Icc 1 Y).filter fun p : ℕ => p.Prime ∧ v * 16^r < log p ∧ log p ≤ 2 * (v * 16^r)

theorem band_prime {Y j p : ℕ} (hp : p ∈ dyadicBand Y j) : p.Prime :=
  (mem_filter.mp hp).2.1

theorem band_disjoint (Y : ℕ) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (dyadicBand Y i) (dyadicBand Y j) := by
  rw [disjoint_left]
  intro p hp hq
  have h := (mem_filter.mp hp).2.2
  have g := (mem_filter.mp hq).2.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact g.1.not_ge (h.2.trans (pow_le_pow_right₀ (by norm_num) hlt))
  · exact h.1.not_ge (g.2.trans (pow_le_pow_right₀ (by norm_num) hgt))

theorem initial_power {j j₀ : ℕ} (hj : j₀ ≤ j) (hc : j % 4 = j₀ % 4) :
    (2 : ℝ)^j = 2^j₀ * 16^((j-j₀)/4) := by
  have h : j = j₀ + 4 * ((j-j₀)/4) := by omega
  conv => lhs; rw [h]
  rw [pow_add, pow_mul]
  norm_num

theorem aligned_band {j j₀ : ℕ} (Y : ℕ) (hj : j₀ ≤ j) (hc : j % 4 = j₀ % 4) :
    dyadicBand Y j = hughesBand Y (2^j₀) ((j-j₀)/4) := by
  unfold dyadicBand hughesBand
  rw [pow_succ', initial_power hj hc]

/-- Pick a single start for an entire residue list. -/
theorem list_start (r : ℕ) (hr : r < 4) {H : ℝ} (hH : 1 ≤ H) :
    ∃ j₀ : ℕ, j₀ % 4 = r ∧ H ≤ 2^j₀ ∧ (2 : ℝ)^j₀ ≤ 16 * H ∧
      ∀ j : ℕ, j % 4 = r → H ≤ 2^j → j₀ ≤ j := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt H (by norm_num : (1:ℝ) < 2)
  have h : ∃ j : ℕ, j % 4 = r ∧ H ≤ 2^j := by
    refine ⟨4*n+r, by omega, hn.le.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let j₀ := Nat.find h
  have hs : j₀ % 4 = r ∧ H ≤ 2^j₀ := Nat.find_spec h
  have hm (j : ℕ) (hj : j % 4 = r) (h2 : H ≤ 2^j) : j₀ ≤ j :=
    Nat.find_min' h ⟨hj,h2⟩
  refine ⟨j₀,hs.1,hs.2,?_,hm⟩
  by_cases he : 4 ≤ j₀
  · have hl : 2^(j₀-4) < H := lt_of_not_ge fun e => by
      have hx := hm (j₀-4) (by omega) e
      omega
    rw [show j₀ = 4 + (j₀-4) by omega, pow_add]
    norm_num
    linarith
  · have hu : (2 : ℝ)^j₀ ≤ 2^4 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hu
    linarith

theorem hughes_parameters {η : ℝ} (hη : 0 < η) (hη' : η < 1/16) :
    0 < 1/2 - η/2 ∧ 1/2 - η/2 < 1/2 ∧ 0 < η/4 ∧
    η/4 < min (1/2 - η/2) ((1 - 2*(1/2 - η/2))/3) := by
  rw [lt_min_iff]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem band_lower {Y j p w : ℕ} (hp : p ∈ dyadicBand Y j)
    (h : log w ≤ (2:ℝ)^j) : w < p := by
  by_contra! h'
  have hlog := (h.trans_lt (mem_filter.mp hp).2.2.1)
  exact hlog.not_ge (log_le_log (by exact_mod_cast (band_prime hp).pos) (by exact_mod_cast h'))

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

open Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite absolute-cofactor form of Hughes, prime part of Theorems 12
and 36, for any finite set of positive cofactor indices and the fixed shift s.
Y bounds every individual prime in the prescribed bands. -/
def Published (ι : Type*) [Fintype ι] [DecidableEq ι]
    (s : ℤ) (x θ κ C B E : ℝ) (K : ℕ) : Prop :=
  ∀ (Y w : ℕ) (H : Finset ℕ) (v : ℝ) (r : ι → ℕ),
    Fintype.card ι = K → Function.Injective r →
    (∀ h ∈ H, 0 < h) →
    C * log (log x) ≤ v → v ≤ (log x)^κ →
    (∀ i, 2 * (v * 16^(r i)) ≤ (log x)^θ) →
    (log x)^B ≤ (w:ℝ) → (w:ℝ) ≤ exp ((log x) ^ (1 - κ)) →
    exp ((log x)^θ) ≤ Y →
    Hughes H (Fintype.piFinset (fun i => hughesBand Y v (r i)))
      (windowGap s x (primeGap s w)) E

/-- The dyadic bands can be reused as x changes. The width ratio is 2,
and adjacent indices of one list multiply the lower logarithm by 16. -/
theorem published_to_dyadic {s : ℤ} {x θ κ C B E H₀ : ℝ} {K w Y : ℕ}
    {H : Finset ℕ} {j : ι → ℕ} {r : ℕ}
    (h : Published ι s x θ κ C B E K)
    (hK : Fintype.card ι = K) (hH : ∀ a ∈ H, 0 < a)
    (h₀ : 1 ≤ H₀) (hr : r < 4) (hj : Function.Injective j)
    (hmod : ∀ i, j i % 4 = r) (hlo : ∀ i, H₀ ≤ (2:ℝ)^(j i))
    (hhi : ∀ i, (2:ℝ)^(j i+1) ≤ (log x)^θ)
    (hC : C * log (log x) ≤ H₀) (hk : 16 * H₀ ≤ (log x)^κ)
    (hw : (log x)^B ≤ (w:ℝ)) (hw' : (w:ℝ) ≤ exp ((log x) ^ (1 - κ)))
    (hY : exp ((log x)^θ) ≤ Y) :
    Hughes H (Fintype.piFinset (fun i => dyadicBand Y (j i))) (windowGap s x (primeGap s w)) E := by
  obtain ⟨m,hm,h₁,h₂,h₃⟩ := list_start r hr h₀
  let k (i : ι) := (j i - m)/4
  have hle (i : ι) := h₃ (j i) (hmod i) (hlo i)
  have he (i : ι) : (2:ℝ)^(j i) = 2^m * 16^(k i) :=
    initial_power (hle i) ((hmod i).trans hm.symm)
  have ht (i : ι) : 2 * ((2:ℝ)^m * 16^(k i)) ≤ (log x)^θ := by
    rw [← he i, ← pow_succ']
    exact hhi i
  have hki : Function.Injective k := by
    intro a b e
    apply hj
    have := hle a
    have := hle b
    have ha := hmod a
    have hb := hmod b
    unfold k at e
    omega
  have heq : (fun i => dyadicBand Y (j i)) = (fun i => hughesBand Y (2^m) (k i)) :=
    funext fun i => aligned_band Y (hle i) ((hmod i).trans hm.symm)
  rw [heq]
  exact h Y w H _ k hK hki hH (hC.trans h₁) (h₂.trans hk) ht hw hw' hY

end BeyondBox.MarkedComparison
