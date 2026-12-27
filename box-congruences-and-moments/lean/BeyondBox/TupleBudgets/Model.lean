module

public import BeyondBox.TupleBudgets.WeightCut

/-!
# Constructing all hypotheses of the weighted geometric comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

variable {ι : Type*} [Fintype ι]

/-- No prime sums or sieved tuple estimates occur in this hypothesis.
The ambient length H can exceed the subinterval length by any amount. -/
structure Origin (m u H : ι → ℝ) (U : Finset ℕ) (a b : ι → ℕ)
    (C q X : ℕ) (s : ℤ) (L F R η : ℝ) : Prop where
  intervals : ∀ i, IntervalScale L F η (m i) (u i) (H i) (a i) (b i) C
  major : ∀ i, (b i:ℝ) - a i ≤ H i
  visible : ∀ i, U ⊆ logPrimes (u i)
  first : initial (weightCut L R) ⊆ U
  cutoff : ∀ i, L^η ≤ u i
  modulus : 0 < q
  admissible : q.Coprime s.natAbs
  upper : log X ≤ (6/5)*L
  product : q * (∏ i, b i) ≤ X

theorem model_scale (ι : Type*) [Fintype ι] [Nonempty ι] (P : ProductInput)
    (hl : HumphriesInput) {s : ℤ} (hs : s ≠ 0)
    {F R η : ℝ} (hF : 0 ≤ F) (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {m u H : ι → ℝ} {U a b C q X},
      Origin m u H U a b C q X s L F R η →
      ∃ D : ModelData (fun i => logPrimes (u i)) U a b (weightCut L R) C q (depth L) s,
        D.Scale H L (R+1) := by
  filter_upwards [weight_scale_eventually P s (Fintype.card ι) hR hη,
    cut_eventually P s, (tendsto_rpow_atTop hη).eventually_ge_atTop P.threshold,
    coordinate_eventually (R := P.R) hl hF (show 0 ≤ (R+1)+1 by linarith)
      hη P.positive] with L g c ht hc
  intro m u H U a b C q X h
  have hd (i : ι) : ∃ d : CoordinateData (logPrimes (u i)) (a i) (b i) C,
      0 < d.δ ∧ LogBudget (logPrimes (u i)) (b i) d.D d.j d.δ d.s
        (H i) L ((R+1)+1) := by
    obtain ⟨_,hr,hm,_⟩ := P.since (ht.trans (h.cutoff i))
    exact hc (h.intervals i) hr (hm _ le_rfl)
  choose d he using hd
  have hbp : 0 < ∏ i, b i := prod_pos fun i _ =>
    (h.intervals i).left.trans_le (h.intervals i).order
  have hq := Nat.le_mul_of_pos_right q hbp
  have hx := h.modulus.trans_le (hq.trans h.product)
  have hb := c.product_below hx h.upper hs
  have hr := (h.product.trans (Nat.le_mul_of_pos_right X (Int.natAbs_pos.mpr hs))).trans_lt hb
  let i := Classical.arbitrary ι
  let D : ModelData (fun i => logPrimes (u i)) U a b (weightCut L R) C q (depth L) s :=
    { prime := fun i => logPrimes_prime _
      hab := fun i => (h.intervals i).order
      cap := (h.intervals i).left.trans_le ((h.intervals i).order.trans (h.intervals i).cap)
      localData := d
      common := h.visible
      firstPrimes := h.first
      cutoffPos := g.positive
      shift := hs
      large := g.shift
      modulus := h.modulus
      admissible := h.admissible
      productSize := hr
      modulusSize := hq.trans_lt hr
      wtSmall := g.tail (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)])
      seriesSmall := g.tail (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]) }
  refine ⟨D,?_,?_,g.mertens,g.error⟩
  · linarith [g.large]
  · exact ⟨fun i => (h.intervals i).length,h.major,fun i =>
      (h.intervals i).left.trans_le (h.intervals i).order,
      fun i => (he i).1,fun i => (he i).2⟩

/-- A common range which includes all observed valuations even for bounded Z. -/
def visible (L R ρ : ℝ) := initial (weightCut L R) ∪ logPrimes (L^ρ)

theorem visible_subset {s : ℤ} {k : ℕ} {L R ρ η u : ℝ} (g : WeightScale s k L R η)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hu : L^(ρ+η) ≤ u) :
    visible L R ρ ⊆ logPrimes u := by
  have h₁ : 1 ≤ L := by linarith [g.large]
  rw [visible,ProductInput.initial_eq g.positive]
  exact union_subset (logPrimes_mono (g.reserve.trans
    ((Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : η ≤ ρ+η)).trans hu)))
    (logPrimes_mono ((Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : ρ ≤ ρ+η)).trans hu))

theorem band_subset {U : Finset ℕ} {u t : ℝ} {j : ℕ}
    (h : U ⊆ logPrimes t) (hl : t ≤ (2:ℝ)^j) (hu : (2:ℝ)^(j+1) ≤ u) :
    band j ⊆ logPrimes u \ U := by
  intro p hp
  obtain ⟨hpr,h₁,h₂⟩ := band_mem.mp hp
  exact mem_sdiff.mpr ⟨logPrimes_mem.mpr ⟨hpr,h₂.trans hu⟩,
    fun hx => h₁.not_ge ((logPrimes_mem.mp (h hx)).2.trans hl)⟩

end BeyondBox.TupleBudgets
