module

public import BeyondBox.NewPoints.Counting
public import BeyondBox.NewPoints.Actions

/-!
# Proportions and lower bounds for discriminant-ordered families
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.NewPoints

section

open scoped Topology

variable {M N : ℝ → ℝ} {a₀ b₀ : ℝ}

/-- Epsilon losses are uniform once the numerator and denominator
families have been fixed. -/
def Rate (M : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, M X ≤ C * X^(β+ε)

theorem Lower.mono (h : Lower M a₀) (hm : ∀ X, M X ≤ N X) : Lower N a₀ := by
  obtain ⟨c,hc,hm'⟩ := h
  exact ⟨c,hc,hm'.mono (fun X hX => hX.trans (hm X))⟩

theorem proportion_rate (hu : Upper M b₀) (hl : Lower N a₀) :
    Rate (fun X => M X / N X) (b₀-a₀) := by
  intro ε hε
  obtain ⟨C,hC,hM⟩ := hu ε hε
  obtain ⟨c,hc,hN⟩ := hl
  refine ⟨C/c, by positivity, ?_⟩
  filter_upwards [hN,eventually_ge_atTop (2 : ℝ)] with X hn hx
  have hx' : 0 < X := by linarith
  have hn' : 0 < N X := lt_of_lt_of_le (by positivity) hn
  rw [div_le_iff₀ hn']
  calc
    _ ≤ C * X^(b₀+ε) := hM X hx
    _ = C/c * X^(b₀-a₀+ε) * (c * X^a₀) := by
      rw [mul_mul_mul_comm, div_mul_cancel₀ _ hc.ne', ← Real.rpow_add hx',
        show b₀-a₀+ε+a₀ = b₀+ε by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

theorem Rate.vanish (h : Rate M b₀) (hb : b₀ < 0) (hm : ∀ X, 0 ≤ M X) :
    Tendsto M atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h (-b₀/2) (by linarith)
  have ht : Tendsto (fun X : ℝ => C * X^(b₀+ -b₀/2)) atTop (𝓝 0) := by
    rw [show b₀ + -b₀/2 = -(-b₀/2) by ring]
    simpa using (tendsto_rpow_neg_atTop (show 0 < -b₀/2 by linarith)).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall hm) hc

theorem density_zero (hu : Upper M b₀) (hl : Lower N a₀) (hlt : b₀ < a₀)
    (hm : ∀ X, 0 ≤ M X) (hn : ∀ X, 0 ≤ N X) :
    Tendsto (fun X => M X / N X) atTop (𝓝 0) :=
  (proportion_rate hu hl).vanish (sub_neg.mpr hlt) (fun X => div_nonneg (hm X) (hn X))

/-- The lower half of the weak Malle prediction. -/
def WeakLower (N : ℝ → ℝ) (a₀ : ℝ) := ∀ ε : ℝ, 0 < ε → Lower N (a₀-ε)

theorem weak_density_zero (hu : Upper M b₀) (hl : WeakLower N a₀) (hlt : b₀ < a₀)
    (hm : ∀ X, 0 ≤ M X) (hn : ∀ X, 0 ≤ N X) :
    Tendsto (fun X => M X / N X) atTop (𝓝 0) :=
  density_zero hu (hl ((a₀-b₀)/2) (by linarith)) (by linarith) hm hn

variable {P K : Type} [DecidableEq K] {disc : P → ℕ}

/-- Points may yield the same field. A family can impose arbitrary
group and local conditions through its field set at each X. -/
def acquiring (h : PointBound disc AllPoints b₀) (key : P → K) (F : ℝ → Finset K)
    (X : ℝ) : ℝ := (((F X) ∩ ((points h X).image key)).card : ℝ)

def total (F : ℝ → Finset K) (X : ℝ) : ℝ := (F X).card

theorem acquiring_upper (h : PointBound disc AllPoints b₀) (key : P → K)
    (F : ℝ → Finset K) : Upper (acquiring h key F) b₀ := by
  apply h.upper.mono
  intro X _
  exact Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_image_le)

def rare (h : PointBound disc AllPoints b₀) (key : P → K) (F : ℝ → Finset K)
    (δ : ℝ) :=
  Rate (fun X => acquiring h key F X / total F X) (-δ) ∧
    Tendsto (fun X => acquiring h key F X / total F X) atTop (𝓝 0)

theorem fields_rare (h : PointBound disc AllPoints b₀) (key : P → K)
    {F : ℝ → Finset K} {δ : ℝ} (hd : 0 < δ) (hF : Lower (total F) (b₀+δ)) :
    rare h key F δ := by
  have hu := acquiring_upper h key F
  refine ⟨?_,density_zero hu hF (by linarith) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _)⟩
  simpa only [show b₀-(b₀+δ) = -δ by ring] using proportion_rate hu hF

/-- The same Bhargava--Shankar--Wang lower bound gives the asserted rates
both in the symmetric subfamily and among all fields of the given degree. -/
theorem sn_and_all {n : ℕ} (hn : 3 ≤ n) (h : PointBound disc AllPoints (1/2))
    (key : P → K) {Sn allFields : ℝ → Finset K} (hs : ∀ X, Sn X ⊆ allFields X)
    (BSW : Lower (total Sn) (1/2 + 1/(n-1 : ℝ))) :
    rare h key Sn (1/(n-1 : ℝ)) ∧ rare h key allFields (1/(n-1 : ℝ)) := by
  have h₃ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 1/(n-1 : ℝ) := one_div_pos.mpr (by linarith)
  exact ⟨fields_rare h key hd BSW, fields_rare h key hd
    (BSW.mono (fun X => Nat.cast_le.mpr (card_le_card (hs X))))⟩

theorem quadratic (h : PointBound disc AllPoints (1/2)) (key : P → K)
    {F : ℝ → Finset K} (quadraticFields : Lower (total F) 1) :
    rare h key F (1/2) :=
  fields_rare h key (by norm_num) (by simpa only [show (1/2:ℝ)+1/2 = 1 by norm_num] using quadraticFields)

end

section

open scoped Topology

/-- Weak Malle suffices with no quantitative lower estimate for a fixed
family beyond its lower half, as long as the action is faithful. -/
theorem malle_fields {G P K : Type} [Group G] [Fintype G] [Nontrivial G]
    [DecidableEq K] {disc : P → ℕ} {ind : G → ℕ} (hi : ∀ τ, τ ≠ 1 → 0 < ind τ)
    (h : PointBound disc AllPoints (b ind)) (key : P → K) {F : ℝ → Finset K}
    (hF : WeakLower (total F) (a ind)) :
    Tendsto (fun X => acquiring h key F X / total F X) atTop (𝓝 0) :=
  weak_density_zero (acquiring_upper h key F) hF (b_lt_a hi)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)

end

end BeyondBox.NewPoints
