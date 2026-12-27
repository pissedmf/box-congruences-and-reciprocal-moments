module

public import BeyondBox.MarkedThreshold.Fit

/-!
# All primary and reserve tags under one common choice of K
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

variable {α : Type*} [Fintype α] [DecidableEq α] {s : ℤ} {X d p : ℕ}
    {D : Layout α} {J : Option α → Finset ℕ} {V : Ambient J s X}
    {θ κ T : ℝ} {H : PrimeOffer s θ κ (2*p+2)} {B : ProgressionOffer (p+6)}

variable {L : ℝ} {f r : ℕ}

namespace Frame

variable (G : Frame D V θ κ T d) (h : Ready H B (Fintype.card α) d T)

include G h in
theorem sizes (hs : 0 < s.natAbs) (he : p = precision α d f r)
    (hl : 1 ≤ L) (hu : L ≤ T^d) :
    Layout.Sizes D s X (H.k+1) (cutoffSize T (power H d)) (T^p) (T^loss α d f) (L^r) := by
  refine sizes_of_logs G.hX (G.w_le h) hs (shift_le h) h.squared (G.log_budget h f)
    (G.harmonic_budget h f) ?_ (one_le_pow₀ hl) (saving_budget h he (zero_le_one.trans hl) hu)
  exact (G.tag_bound h).trans (le_self_pow₀ h.one (by unfold loss; omega))

end Frame

theorem slots (k : ℕ) : Fintype.card (Option (Fin k)) = k + 1 := by
  rw [Fintype.card_option,Fintype.card_fin]

/-- The exact bound offered for a prescribed box, a fixed number k+1 of slots
and every admissible adaptive family of at most L^f cells. -/
def MarkedBound (γ : Type*) [Nonempty α] (D : Layout α) (V : Ambient J s X)
    (L : ℝ) (k f r : ℕ) : Prop :=
  ∀ (I : ∀ u : ↥(D.search (k+1)).tags, Partition.Intervals J ((D.search (k+1)).coord u.val.1) γ),
    (∀ u, ∀ y, (((I u).cells y).card:ℝ) ≤ L^f) →
    (∀ u, ∀ y, ∀ c ∈ (I u).cells y,
      (I u).upper y c ≤ V.ceiling ((D.search (k+1)).coord u.val.1)) →
    ∀ A : Finset ℕ, ∑ b, |∑ x : ↥(Fintype.piFinset J),
      (mangoldt s (∏ i, x.val i) - integerWeight s (∏ i, x.val i)) *
        (Layout.records (D := D) (slots k) I V A).K x.val b| ≤ 15 * X / L^r

theorem Frame.uniform (γ : Type*) [Nonempty α] (G : Frame D V θ κ T d)
    (h : Ready H B (Fintype.card α) d T) (hs : 0 < s.natAbs)
    (he : p = precision α d f r) (hl : 1 ≤ L) (hu : L ≤ T^d) :
    MarkedBound γ D V L H.k f r := by
  have hp := zero_lt_one.trans_le hl
  have ht := G.threshold_precision h (Frame.cell_budget h f hp.le hu) (G.log_budget h f)
  intro I hC hI A
  exact Layout.labelled_comparison (D := D) (slots H.k) I (G.estimates h) ht
    (G.sizes h hs he hl hu) (pow_nonneg hp.le f) hC hI A

open Filter

/-- H is invoked only after setting the required logarithmic saving.
Once the slot count is chosen, the threshold is uniform in all boxes
and all choices of intervals. -/
theorem eventual_uniform (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (s : ℤ) (hs : 0 < s.natAbs) (f r : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η < 1/16)
    (H : HughesInput s) (B : DistributionInput) :
    ∃ k : ℕ, ∀ᶠ L : ℝ in atTop, ∀ {J : Option α → Finset ℕ} {X : ℕ} (V : Ambient J s X),
      Comparable V L → ∀ D : Layout α, D.Y = X → D.cap = divisions L →
      (∀ u, L^η ≤ D.lower u) → (∀ u, D.upper u ≤ L^(1/2-η)) →
      ∀ γ : Type*, MarkedBound γ D V L k f r := by
  have hδ : 0 < η/16 := by linarith
  obtain ⟨d,hd⟩ := exists_nat_gt (2/(η/16))
  rw [div_lt_iff₀ hδ,mul_comm] at hd
  let m := precision α d f r
  obtain ⟨ht,hu,hk,hk'⟩ := hughes_parameters hη hη'
  obtain ⟨P⟩ := H _ _ ht hu hk hk' (2*m+2) (by omega)
  obtain ⟨Q⟩ := B (m+6) (by omega)
  refine ⟨P.k,?_⟩
  have htend : Tendsto (fun L : ℝ => L^(η/16)) atTop atTop := tendsto_rpow_atTop hδ
  filter_upwards [eventually_ge_atTop (4:ℝ),
    htend.eventually (eventually_ready P Q (Fintype.card α) d)] with L hl hv
  intro J X V hV D hY hcap hh hl' γ
  have hw : WindowScale L η (L^(η/16)) d := ⟨hl,hη,hη',hv.large,rfl,hd.le⟩
  exact (fit hw hV hY hcap hh hl').uniform γ hv hs rfl hw.one (by linarith [hw.wide])

end BeyondBox.MarkedThreshold
