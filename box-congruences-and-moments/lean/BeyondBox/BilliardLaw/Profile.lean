module

public import BeyondBox.BilliardLaw.Events
public import BeyondBox.BilliardLaw.Sharp
public import BeyondBox.BilliardLaw.Positive
public import BeyondBox.BilliardLaw.Tolerances

/-!
# Uniform second moment estimate for the constructed tables
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open scoped ENNReal

/-- At each scale this collects the first moment and the determinant-rectangle
bound. The constants are chosen independently of the tolerances. -/
structure Profile (i : ℕ) (B : Finset ℕ) (D U V : ℝ) : Prop where
  large : 2 ≤ i
  balanced : ∀ n ∈ B, Balanced i n
  lower : D * (X i * density i) ^ 2 ≤ ((goodPairs B).card : ℝ)
  upper : ((goodPairs B).card : ℝ) ≤ U * (X i * density i) ^ 2
  sharp : ∀ {h : ℕ}, h < i → ∀ {p : ℕ × ℕ}, Reduced h p → ∀ {t u : ℝ},
    0 < u → u ≤ t → t ≤ 1 → √(X (i-h)) ≤ X (i-h) * t →
    ((neighbors p B h i t u).card : ℝ) ≤
      V * (X (i-h) * t) * X (i-h) * density i ^ 2 * skew h i

theorem profiles (hF : FordUpper) (hT : Tables) :
    ∃ (B : ℕ → Finset ℕ) (D U V : ℝ), 0 < D ∧ 0 < U ∧ 0 < V ∧
      ∀ᶠ i in atTop, Profile i (B i) D U V := by
  obtain ⟨T,K,hT₁,hK,hT⟩ := hT
  have hsm : 0 < 1 / (4 * (2 * K + 10)) := by
    have : 0 < K := by linarith
    positivity
  obtain ⟨ξ,R,D,hξ,hξ',hR,hD,ht⟩ := hT _ hsm
  obtain ⟨U,hU,hB⟩ := balanced_upper hF
  obtain ⟨C,hC,hc⟩ := density_comparison T ξ (by linarith) hξ
  obtain ⟨L,hL,hl⟩ := prefix_loss
  let V := 5488 * T ^ 2 * (R * L * C) ^ 2
  have hV : 0 < V := by
    have : 0 < T := by linarith
    unfold V
    positivity
  have h : ∀ᶠ i in atTop, ∃ B, Profile i B D (U ^ 2) V := by
    filter_upwards [ht, hB, hc, eventually_ge_atTop 2] with i ht' hB' hc' hi
    obtain ⟨A⟩ := ht'
    have hpair : ((goodPairs A.B).card : ℝ) ≤ (A.B.card : ℝ) ^ 2 := by
      exact_mod_cast (goodPairs_card (B := A.B))
    refine ⟨A.B, hi, A.balanced, A.lower, ?_, ?_⟩
    · rw [← mul_pow]
      exact hpair.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hB' _ A.balanced) _)
    · intro k hk p hp t u hu hut ht hs
      exact A.large_neighbors hT₁ hK hR hξ' hL hl
        (hc' A.m A.scale A.maximal).2 hk hp hu hut ht hs
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp h
  choose! B hB using hi₀
  exact ⟨B,D,U^2,V,hD,sq_pos_of_pos hU,hV,eventually_atTop.mpr ⟨i₀,hB⟩⟩

namespace Profile

variable {B F : Finset ℕ} {i j : ℕ} {D U V : ℝ} {τ : ℕ → ℝ}

theorem event_lower (P : Profile i B D U V) (hτ : Tolerances τ) :
    2 * D * scaleMass τ i ≤ volume.real (event B i (τ i)) := by
  have ht := hτ.pos i
  have hx := X_pos i
  rw [event_measure P.balanced ht (by linarith [hτ.bound i]), scaleMass_eq _ P.large]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right P.lower (by unfold radius; positivity))
  unfold radius
  exact le_of_eq (by field_simp)

theorem event_upper (P : Profile i B D U V) (hτ : Tolerances τ) :
    volume.real (event B i (τ i)) ≤ 2 * U * scaleMass τ i := by
  have ht := hτ.pos i
  have hx := X_pos i
  rw [event_measure P.balanced ht (by linarith [hτ.bound i]), scaleMass_eq _ P.large]
  refine (mul_le_mul_of_nonneg_right P.upper (by unfold radius; positivity)).trans ?_
  unfold radius
  exact le_of_eq (by field_simp)

theorem overlap (P : Profile i B D U V) (hτ : Tolerances τ) (hij : i < j)
    {A G : ℝ} (hA : 0 < A) (hG : 0 ≤ G)
    (h : ∀ p ∈ goodPairs B, ((neighbors p F i j (τ i) (τ j)).card : ℝ) ≤
      A * (X (j-i) * τ i) * X (j-i) * G) :
    volume.real (event B i (τ i) ∩ event F j (τ j)) ≤
      2 * U * A * (scaleMass τ i * (τ j * G)) := by
  have ht := hτ.pos i
  have ht' := hτ.pos j
  have hx := X_pos i
  have hy := X_pos (j-i)
  have he : X j = X i * X (j-i) := by rw [← X_add, Nat.add_sub_of_le hij.le]
  refine (overlap_count ht' h).trans ((mul_le_mul_of_nonneg_right P.upper
    (by unfold radius; positivity)).trans ?_)
  rw [scaleMass_eq _ P.large, radius, he]
  exact le_of_eq (by field_simp)

/-- The two separate bounds in the overlap proposition. The first estimate
also holds above the transition. -/
theorem overlap_cases (P : Profile i B D U V) (Q : Profile j F D U V) (hV : 0 < V)
    (hτ : Tolerances τ) (hij : i < j) :
    volume.real (event B i (τ i) ∩ event F j (τ j)) ≤
        2 * U * 784 * (scaleMass τ i * τ j) ∧
    (√(X (j-i)) ≤ X (j-i) * τ i →
      volume.real (event B i (τ i) ∩ event F j (τ j)) ≤
        2 * U * V * (scaleMass τ i * skew i j * scaleMass τ j)) := by
  have ht := hτ.pos j
  have ht' := hτ.anti hij.le
  have ht'' : τ i ≤ 1 := by linarith [hτ.bound i]
  constructor
  · have h := P.overlap (F := F) hτ hij (by norm_num : (0 : ℝ) < 784)
      zero_le_one (fun p hp => by
        rw [mul_one]
        exact neighbor_card (reduced_of_pair P.balanced hp) Q.balanced hij ht ht' ht'')
    rwa [mul_one (τ j)] at h
  · intro hs
    have h := P.overlap (F := F) hτ hij hV
      (mul_nonneg (sq_nonneg (density j)) (skew_nonneg i j))
      (fun p hp => by
        rw [← mul_assoc _ (density j ^ 2) (skew i j)]
        exact Q.sharp hij (reduced_of_pair P.balanced hp) ht ht' ht'' hs)
    rwa [show scaleMass τ i * (τ j * (density j ^ 2 * skew i j)) =
      scaleMass τ i * skew i j * scaleMass τ j by rw [scaleMass_eq _ Q.large]; ring] at h

theorem offdiag (P : Profile i B D U V) (Q : Profile j F D U V)
    (hU : 0 < U) (hV : 0 < V) (hτ : Tolerances τ) (hij : i < j) :
    volume.real (event B i (τ i) ∩ event F j (τ j)) ≤
      2 * U * (784 + V) * boundTerm (scaleMass τ) decay i j := by
  obtain ⟨hshort,hlong⟩ := P.overlap_cases Q hV hτ hij
  have hw := hτ.mass_pos i
  have hw' := hτ.mass_pos j
  have hsk := skew_nonneg i j
  have hq := decay_pos
  have he : boundTerm (scaleMass τ) decay i j =
      scaleMass τ i * decay ^ (j - i) + scaleMass τ i * skew i j * scaleMass τ j := by
    simp [boundTerm, geomTerm, skewTerm, hij, hij.le, hij.not_ge, hij.not_gt]
  rw [he]
  by_cases hs : √(X (j-i)) ≤ X (j-i) * τ i
  · exact (hlong hs).trans (mul_le_mul_of_nonneg (by gcongr; linarith)
      (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity))
  · have htj := hτ.pos j
    have hlow := (hτ.anti hij.le).trans (decay_small (lt_of_not_ge hs))
    exact hshort.trans (mul_le_mul_of_nonneg (by gcongr; linarith)
      ((mul_le_mul_of_nonneg_left hlow hw.le).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity) (by positivity))

end Profile

theorem profile_pairs {B : ℕ → Finset ℕ} {τ : ℕ → ℝ} (hτ : Tolerances τ)
    {D U V : ℝ} (hU : 0 < U) (hV : 0 < V) {i j : ℕ}
    (P : Profile i (B i) D U V) (Q : Profile j (B j) D U V) :
    volume.real (event (B i) i (τ i) ∩ event (B j) j (τ j)) ≤
      2 * U * (784 + V) * boundTerm (scaleMass τ) decay i j := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact P.offdiag Q hU hV hτ hij
  · rw [Set.inter_self]
    have hw := hτ.mass_pos i
    refine (P.event_upper hτ).trans ?_
    have h : boundTerm (scaleMass τ) decay i i = scaleMass τ i + scaleMass τ i := by
      simp [boundTerm, geomTerm, skewTerm]
    rw [h]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (by linarith))
      (le_add_of_nonneg_right hw.le) hw.le (by positivity)
  · rw [Set.inter_comm, term_flip]
    exact Q.offdiag P hU hV hτ hji

def success (B : ℕ → Finset ℕ) (τ : ℕ → ℝ) (i : ℕ) : Set ℝ := event (B i) i (τ i)

theorem uniform_recurring (hF : FordUpper) (hT : Tables) :
    ∃ (B : ℕ → Finset ℕ) (c₀ : ℝ≥0∞), 0 < c₀ ∧ (∀ᶠ i in atTop, ∀ n ∈ B i, Balanced i n) ∧
      ∀ τ : ℕ → ℝ, Tolerances τ → ¬ Summable (scaleMass τ) →
        c₀ ≤ volume (recurring (success B τ)) := by
  obtain ⟨B,D,U,V,hD,hU,hV,h⟩ := profiles hF hT
  obtain ⟨i₀,hi⟩ := eventually_atTop.mp h
  let A := 2 * U * (784 + V)
  have hA : 0 < A := by unfold A; positivity
  have hq := sub_pos.mpr decay_lt
  refine ⟨B, ENNReal.ofReal ((2 * D) ^ 2 / (4 * (A * (2 * (1 - decay)⁻¹ + 8)))),
    ENNReal.ofReal_pos.mpr (by positivity), h.mono fun _ hp => hp.balanced, ?_⟩
  intro τ ht hs
  exact recurring_lower (E := success B τ) (i₀ := i₀) (show 0 < 2 * D by positivity)
    hA decay_pos decay_lt (K := Set.Icc (1/2) 2) (by finiteness)
    (fun i => measurable_event _ _ _) (fun i hi' => event_subset (hi i hi').balanced (ht.bound i))
    ht.mass_anti (fun i => (ht.mass_pos i).le) hs
    (fun i hi' => (hi i hi').event_lower ht) (fun i hi' j hj' =>
      profile_pairs ht hU hV (hi i hi') (hi j hj'))

end BeyondBox.BilliardLaw
