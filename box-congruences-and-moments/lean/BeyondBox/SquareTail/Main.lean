module

public import BeyondBox.SquareTail.Scale
public import BeyondBox.SquareTail.Multiplicity
public import BeyondBox.SquareTail.Mass
public import BeyondBox.SquareTail.Boxes
public import BeyondBox.SquareTail.Compare

/-!
# Power saving for the total number of large extra exceptions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Filter Real OAI.NumberTheory.Vojta

variable {κ δ σ C H t : ℝ} {K N D : ℕ} {U : ℝ → Site → Prop}

/-- Conditions on how far along the positive real axis to work. -/
structure Ready (H t C σ : ℝ) (K N D : ℕ) : Prop where
  large : 16 ≤ H
  constant : 2*C ≤ H
  poly : (D : ℝ) ≤ H^t
  levels : (N : ℝ)+1 ≤ H^t
  good : (K : ℝ) ≤ H^t
  scale : 100 ≤ H^t
  short : 2*C+1 ≤ H^t
  long : C * fibreConstant C ≤ H^t
  logScale : 1 ≤ log (H^t)
  logarithm : 20*log H ≤ H^t
  threshold : PrimeThreshold (H^t)
  factors : 5 ≤ H^σ

theorem ready (ht : 0 < t) (hσ : 0 < σ) (C : ℝ) (K N D : ℕ) :
    ∀ᶠ H in atTop, Ready H t C σ K N D := by
  have h := tendsto_rpow_atTop ht
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop (2*C),
    h.eventually (eventually_ge_atTop (D:ℝ)),h.eventually (eventually_ge_atTop ((N:ℝ)+1)),
    h.eventually (eventually_ge_atTop (K:ℝ)),h.eventually (eventually_ge_atTop (100:ℝ)),
    h.eventually (eventually_ge_atTop (2*C+1)),
    h.eventually (eventually_ge_atTop (C*fibreConstant C)),
    h.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))),
    log_small ht,h.eventually prime_threshold,
    (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (5:ℝ))] with H h₁ h₂ h₃ h₄ h₅
      h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩

/-- A fixed principal open can be prescribed before the height varies. -/
theorem large_tuple {s : ℕ} {f : RingAt (3*s)} {S : Finset Site}
    (hf : f ≠ 0) (hκ : 0 < κ) (hk : κ < 2) (hC : 1 ≤ C)
    (ht : t ≤ 1) (hm : 30*t ≤ 4-κ-fibreExponent κ) (hN : H^(fibreExponent κ)*H^t ≤ (H^t)^N)
    (hr : Ready H t C σ K N f.totalDegree)
    (hc : ∀ x ∈ S, ∃ q, Conditions H κ δ σ C q x)
    (hb : H^(5-κ-t) ≤ (S.card:ℝ)) :
    ∃ p q l : ℕ, ∃ y : Fin s → Site, (∀ i, y i ∈ S) ∧ Auxiliary y K p q l ∧
      MvPolynomial.eval (coordinates s y) f ≠ 0 ∧
      (5-κ-63*t)*log H ≤ log p + log q + log l := by
  have hH : 1 ≤ H := by linarith [hr.large]
  have h₀ : 0 < H := by linarith
  have hS : S.Nonempty :=
    card_pos.mp (by exact_mod_cast (rpow_pos_of_pos h₀ _).trans_le hb)
  have htop : fibreExponent κ < 3 := max_lt (by linarith) (by linarith)
  obtain ⟨h₁,h₂⟩ := controls htop ht hC hr.large hr.constant hr.logarithm
  have hu : H*H^t ≤ H^(fibreExponent κ)*H^t := by
    have hmin : 1 ≤ fibreExponent κ := by
      have h₁ : κ ≤ fibreExponent κ := le_max_left _ _
      have h₂ : 3-κ ≤ fibreExponent κ := le_max_right _ _
      linarith
    have hle := rpow_le_rpow_of_exponent_le hH hmin
    rw [rpow_one] at hle
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hs := small_logs hH hC h₁ hc
  have ha := box_caps hH hC hr.factors hr.short hr.long hc
  obtain ⟨p,q,l,y,hy,aux,hfy,hv⟩ := tuple hr.scale hr.logScale hr.threshold hr.good
    hr.levels hu hN h₂ hs hS ha ((margin hm hH).trans hb) hf hr.poly
  exact ⟨p,q,l,y,hy,aux,hfy,size_to_logs aux.p_prime aux.q_prime aux.l_prime h₀
    (hb.trans hv)⟩

/-- Explicit loss in the exponent, valid on both sides of three halves. -/
def tailSaving (κ δ : ℝ) := rate κ (fibreExponent κ) δ

/-- The count is uniform over all finite subsets of bad triples in the
domain of the fixed models. -/
theorem large_triples
    (v : ∀ Y : BoxMoments.Geometry.FixedPair, BoxMoments.Vojta.compatible Y → Y.inequality)
    (models : ∀ r : ℕ, Nonempty (Model U r))
    (hκ : 0 < κ) (hk : κ < 2) (hδ : 0 < δ) (hσ : 0 < σ) (hC : 1 ≤ C) :
    0 < tailSaving κ δ ∧ ∀ᶠ H : ℝ in atTop, ∀ S : Finset Site,
      (∀ x ∈ S, U H x) → (∀ x ∈ S, ∃ q, Conditions H κ δ σ C q x) →
      (S.card : ℝ) ≤ H^(5-κ-tailSaving κ δ) := by
  have hmargin : fibreExponent κ < 4-κ := max_lt (by linarith) (by linarith)
  have hsum : κ + fibreExponent κ < 4 := by linarith
  obtain ⟨ht,ht',hm,hs⟩ := saving hsum hδ
  obtain ⟨r,hr⟩ := slots κ hs
  obtain ⟨M⟩ := models r
  obtain ⟨f,hf,B,hB⟩ := compare_product v M hδ (by linarith : 0 < C) κ σ
  obtain ⟨N,hN⟩ := levels ht (fibreExponent κ)
  refine ⟨ht,?_⟩
  filter_upwards [ready ht hσ C M.K N f.totalDegree,incompatible hr B] with H hR hn
  intro S hu hc
  by_contra! hb
  obtain ⟨p,q,l,y,hy,aux,hfy,hv⟩ := large_tuple hf hκ hk hC ht' hm
    (hN H (by linarith [hR.large])) hR hc hb.le
  exact hn _ hv (hB H (by linarith [hR.large]) y (fun i => hu _ (hy i))
    (fun i => hc _ (hy i)) hfy p q l aux)

/-- D05, including the alternative range below three halves. The
fixed-pair height inequality and geometric model data remain explicit inputs. -/
theorem large_explicit {bad : ℝ → Finset (ℕ × Site)}
    (v : ∀ Y : BoxMoments.Geometry.FixedPair, BoxMoments.Vojta.compatible Y → Y.inequality)
    (models : ∀ r : ℕ, Nonempty (Model U r))
    (hκ : 0 < κ) (hk : κ < 2) (hδ : 0 < δ) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hbad : ∀ᶠ H : ℝ in atTop, ∀ w ∈ bad H, U H w.2 ∧ Conditions H κ δ σ C w.1 w.2) :
    0 < tailSaving κ δ ∧ ∀ᶠ H : ℝ in atTop,
      ((bad H).card : ℝ) ≤ (11/σ)^3 * H^(5-κ-tailSaving κ δ) := by
  obtain ⟨ht,h⟩ := large_triples v models hκ hk hδ hσ hC
  refine ⟨ht,?_⟩
  filter_upwards [h,hbad,eventually_gt_atTop (1:ℝ),eventually_ge_atTop C] with H hu hb hH hc
  have hh := restore (κ := κ) (δ := δ) hH hc hσ (bad H) (fun w hw => (hb w hw).2)
  refine hh.trans ?_
  rw [mul_comm ((11/σ)^3)]
  refine mul_le_mul_of_nonneg_right (hu _ ?_ ?_) (by positivity)
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact (hb w hw).1
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact ⟨_,(hb w hw).2⟩

/-- A positive saving for every positive exponent below two. -/
theorem large_positive {bad : ℝ → Finset (ℕ × Site)}
    (v : ∀ Y : BoxMoments.Geometry.FixedPair, BoxMoments.Vojta.compatible Y → Y.inequality)
    (models : ∀ r : ℕ, Nonempty (Model U r))
    (hκ : 0 < κ) (hk : κ < 2) (hδ : 0 < δ) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hbad : ∀ᶠ H : ℝ in atTop, ∀ w ∈ bad H, U H w.2 ∧ Conditions H κ δ σ C w.1 w.2) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ H : ℝ in atTop,
      ((bad H).card : ℝ) ≤ K * H^(5-κ-η) := by
  obtain ⟨ht,h⟩ := large_explicit v models hκ hk hδ hσ hC hbad
  exact ⟨_,ht,(11/σ)^3,by positivity,h⟩

/-- The stated range of the large-exception proposition. -/
theorem large {bad : ℝ → Finset (ℕ × Site)}
    (v : ∀ Y : BoxMoments.Geometry.FixedPair, BoxMoments.Vojta.compatible Y → Y.inequality)
    (models : ∀ r : ℕ, Nonempty (Model U r))
    (hκ : 3/2 ≤ κ) (hk : κ < 2) (hδ : 0 < δ) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hbad : ∀ᶠ H : ℝ in atTop, ∀ w ∈ bad H, U H w.2 ∧ Conditions H κ δ σ C w.1 w.2) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ H : ℝ in atTop,
      ((bad H).card : ℝ) ≤ K * H^(5-κ-η) :=
  large_positive v models (by linarith : 0 < κ) hk hδ hσ hC hbad

/-- Direct specialization of the upstream bounded-degree input. -/
theorem large_upstream {bad : ℝ → Finset (ℕ × Site)}
    (v : TruncatedHeightInequality)
    (models : ∀ r : ℕ, Nonempty (Model U r))
    (hκ : 3/2 ≤ κ) (hk : κ < 2) (hδ : 0 < δ) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hbad : ∀ᶠ H : ℝ in atTop, ∀ w ∈ bad H, U H w.2 ∧ Conditions H κ δ σ C w.1 w.2) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ H : ℝ in atTop,
      ((bad H).card : ℝ) ≤ K * H^(5-κ-η) :=
  large (BoxMoments.Vojta.fixed_pairs v) models hκ hk hδ hσ hC hbad

end BeyondBox.SquareTail
