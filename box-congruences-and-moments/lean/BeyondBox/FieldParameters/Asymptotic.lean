module

public import BeyondBox.FieldParameters.Parameters
public import BeyondBox.FieldParameters.Passage

/-!
# Disconnected fibres and proper invariant subsets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter

variable {τ ν : Type*} {m : ℕ}

/-- A rational point of the j-subset scheme is an invariant set of j sheets.
The equivalence relation records the orbits of the Galois action. -/
def liftable (e : Fin m → Fin m → Prop) (j : ℕ) : Prop :=
  ∃ s : Finset (Fin m), s.card = j ∧ ∀ x ∈ s, ∀ y, e x y → y ∈ s

theorem no_generic_lift {e : Fin m → Fin m → Prop} (he : ∀ x y, e x y)
    {j : ℕ} (hj : j ∈ Ico 1 m) : ¬liftable e j := by
  rintro ⟨s, rfl, hs⟩
  obtain ⟨h1, h2⟩ := mem_Ico.mp hj
  obtain ⟨x, hx⟩ := card_pos.mp h1
  have h : s = univ := eq_univ_of_forall fun y ↦ hs x hx y (he x y)
  simp [h] at h2

theorem proper_orbit {e : Fin m → Fin m → Prop} (he : Equivalence e)
    (hne : ¬∀ x y, e x y) : ∃ j ∈ Ico 1 m, liftable e j := by
  push Not at hne
  obtain ⟨x, y, hxy⟩ := hne
  let s := univ.filter (e x)
  have hx : x ∈ s := mem_filter.mpr ⟨mem_univ _, he.refl x⟩
  have hy : y ∉ s := fun h ↦ hxy (mem_filter.mp h).2
  have hsub : s ⊂ univ := ⟨subset_univ _, fun h ↦ hy (h (mem_univ y))⟩
  have hc : s.card < m := by simpa using card_lt_card hsub
  exact ⟨s.card, mem_Ico.mpr ⟨card_pos.mpr ⟨x, hx⟩, hc⟩, s, rfl,
    fun i hi j hij ↦ mem_filter.mpr ⟨mem_univ _, he.trans (mem_filter.mp hi).2 hij⟩⟩

/-- Serre, Topics in Galois Theory, Proposition 3.4.2, applied to each
finite scheme of invariant subsets with no generic section. -/
structure Fibres (A : Parameters τ ν) (m : ℕ) (connected : τ → Prop) where
  generic : Fin m → Fin m → Prop
  fibre : τ → Fin m → Fin m → Prop
  transitive : ∀ x y, generic x y
  orbit : ∀ t, Equivalence (fibre t)
  criterion : ∀ t, connected t ↔ ∀ x y, fibre t x y
  serre : ∀ j ∈ Ico 1 m, ¬liftable generic j →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (((A.short T).filter fun t ↦ liftable (fibre t) j).card : ℝ) ≤ C * P T

variable {A : Parameters τ ν} {connected : τ → Prop}

theorem thin_bound (H : Fibres A m connected) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (((A.short T).filter fun t ↦ ¬ connected t).card : ℝ) ≤ C * P T := by
  let J := Ico 1 m
  let s := fun (T : ℝ) (j : ℕ) ↦ (A.short T).filter fun t ↦ liftable (H.fibre t) j
  have hc : ∀ j ∈ J, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ((s T j).card : ℝ) ≤ C * P T :=
    fun j hj ↦ H.serre j hj (no_generic_lift H.transitive hj)
  choose! C hC h using hc
  refine ⟨∑ j ∈ J, C j, sum_nonneg hC, ?_⟩
  have he : ∀ᶠ T : ℝ in atTop, ∀ j ∈ J, ((s T j).card : ℝ) ≤ C j * P T :=
    (eventually_all_finset J).mpr h
  filter_upwards [he] with T hT
  have hsub : (A.short T).filter (fun t ↦ ¬ connected t) ⊆ J.biUnion (s T) := by
    intro t ht
    obtain ⟨hs, hn⟩ := mem_filter.mp ht
    obtain ⟨j, hj, he⟩ := proper_orbit (H.orbit t) (mt (H.criterion t).mpr hn)
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hs, he⟩⟩
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum hT)
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

theorem retained_discard {θ : ℝ} (hθ : 0 ≤ θ) (C : Cutoff A θ)
    {params retained : ℝ → Finset τ}
    (ha : ∀ᶠ T : ℝ in atTop, params T ⊆ A.admissible T)
    (hr : ∀ᶠ T : ℝ in atTop, ∀ t ∈ params T,
      A.H t ≤ P T → A.K t ≤ L T → t ∈ retained T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T : ℝ in atTop,
      (((params T) \ (retained T)).card : ℝ) ≤ M * T ^ (2 - σ θ) := by
  obtain ⟨D, hd, h⟩ := C.height
  obtain ⟨E, he, h'⟩ := count_large hθ C
  refine ⟨D+E, by positivity, ?_⟩
  filter_upwards [ha, hr, h, h', eventually_ge_atTop (1:ℝ)] with T hA hR hD hE hT
  have hsub : (params T) \ (retained T) ⊆ A.high T ∪ A.large T := by
    intro t ht
    obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
    rcases le_or_gt (A.H t) (P T) with h1 | h1
    · exact mem_union_right _ <| mem_filter.mpr ⟨(A.mem_short T hT t).mpr h1,
        lt_of_not_ge (fun h2 ↦ hn (hR _ ht h1 h2))⟩
    · exact mem_union_left _ <| mem_filter.mpr ⟨hA ht, h1⟩
  rw [add_mul]
  exact le_trans (by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _))
    (add_le_add hD hE)

end BeyondBox.FieldParameters

/-! ## The parameter asymptotic with an explicit power saving -/

namespace BeyondBox.FieldParameters

open Filter ArithmeticFunction
open scoped Moebius

variable {τ ν X : Type*} {θ I M : ℝ}

/-- Congruence data to be checked in each application. The two partitions
are pointwise. A discrepancy is needed only on the unrestricted lattice.
No averaged estimate of signed tests occurs here. -/
structure Congruences (A : Parameters τ ν) (F : Local X) (G : Region θ) where
  classes : ℝ → ℕ → ℕ → Classes ν
  D : ℝ
  nonneg : 0 ≤ D
  lattice : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
    (classes T k d).q ≤ A.bad * k ^ 3 * d ^ 2 ∧
    (classes T k d).Lattice (A.signedBox T) A.content T D (fun v ↦ A.latticeTest T v k d)
  reading : ∀ᶠ T : ℝ in atTop, ∀ᶠ S : Finset Nat.Primes in atTop, ∀ᶠ n : ℕ in atTop,
    ClassReadings F S n A.bad G T (classes T)

variable {A : Parameters τ ν} {F : Local X} {G : Region θ}

theorem tally_asymptotic (h0 : 0 ≤ θ) (hθ : θ < 1)
    (H : Local.Bounds F A.bad G) (J : Limits F θ I M) (C : Congruences A F G) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ T : ℝ in atTop,
      |A.tally T - T ^ 2 * G.V * I| ≤ C₀ * error θ T := by
  obtain ⟨D, hd, ht⟩ := divisor_square (gamma_pos hθ) ((gamma_le h0).trans (by norm_num))
  have hC := C.nonneg
  have hc := comparisonCost_nonneg G hd
  refine ⟨2 * (A.bad : ℝ) ^ 2 * (2 * C.D + 8) + comparisonCost G D * |M|, by positivity, ?_⟩
  filter_upwards [C.lattice, C.reading, eventually_ge_atTop (1:ℝ)] with T hl hr hT
  have he := lattice_total (f := A.latticeTest T) (g := A.content)
    (s := A.signedBox T) (U := C.classes T) (B := A.bad) h0 hT hC hl
  have hp := pass_to_product H J h0 hθ hT hd ht hr
  have hM := mul_le_mul_of_nonneg_left (le_abs_self M)
    (mul_nonneg hc (error_nonneg (θ := θ) hT))
  unfold Parameters.tally
  refine (abs_sub_le _ (signed (L T) (localArea (C.classes T))) _).trans ?_
  rw [add_mul]
  exact add_le_add he (hp.trans (hM.trans_eq (mul_right_comm _ _ _)))

theorem all_parameters (h0 : 0 ≤ θ) (hθ : θ < 1)
    (H : Local.Bounds F A.bad G) (J : Limits F θ I M) (C : Congruences A F G)
    (K : Cutoff A θ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ T : ℝ in atTop,
      |((A.admissible T).card : ℝ) - G.V / 2 * I * T ^ 2| ≤ C₀ * T ^ (2 - σ θ) := by
  obtain ⟨D, hd, h⟩ := tally_asymptotic h0 hθ H J C
  obtain ⟨E, he, h'⟩ := omitted_parameters h0 K
  refine ⟨(D + E) / 2, by positivity, ?_⟩
  filter_upwards [h, h'] with T hT hT'
  rw [abs_le] at hT hT' ⊢
  unfold error at hT hT'
  constructor <;> linarith

theorem connected_parameters {m : ℕ} {connected : τ → Prop}
    (h0 : 0 ≤ θ) (hθ : θ < 1)
    (H : Local.Bounds F A.bad G) (J : Limits F θ I M) (C : Congruences A F G)
    (K : Cutoff A θ) (R : Fibres A m connected)
    {params : ℝ → Finset τ}
    (hp : ∀ᶠ T : ℝ in atTop, params T = (A.admissible T).filter connected) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ T : ℝ in atTop,
      |((params T).card : ℝ) - G.V / 2 * I * T ^ 2| ≤ C₀ * T ^ (2 - σ θ) := by
  obtain ⟨D, hd, h⟩ := all_parameters h0 hθ H J C K
  obtain ⟨E, he, h'⟩ := thin_bound R
  obtain ⟨B, hb, h''⟩ := K.height
  refine ⟨D+E+B, by positivity, ?_⟩
  filter_upwards [hp, h, h', h'', eventually_ge_atTop (1:ℝ)] with T hp hT hT' hT'' h1
  let U := (A.short T).filter fun t ↦ ¬ connected t
  have hsub : A.admissible T ⊆ params T ∪ U ∪ A.high T := by
    intro t ht
    rcases le_or_gt (A.H t) (P T) with hl | hl
    · refine mem_union_left _ ?_
      by_cases hc : connected t
      · rw [hp]
        exact mem_union_left _ (mem_filter.mpr ⟨ht, hc⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(A.mem_short T h1 t).mpr hl, hc⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hl⟩)
  have hu : ((A.admissible T).card : ℝ) ≤ (params T).card + (U.card : ℝ) + (A.high T).card := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hl : ((params T).card : ℝ) ≤ (A.admissible T).card := by
    rw [hp]
    exact_mod_cast card_filter_le _ _
  have ht := hT'.trans (mul_le_mul_of_nonneg_left (height_le_error h0 h1) he)
  have hE := mul_nonneg he (error_nonneg (θ := θ) h1)
  have hB := mul_nonneg hb (error_nonneg (θ := θ) h1)
  rw [abs_le] at hT ⊢
  change (U.card : ℝ) ≤ _ at ht
  unfold error at ht hE hB hT''
  constructor <;> linarith

end BeyondBox.FieldParameters
