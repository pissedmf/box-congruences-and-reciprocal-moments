module

public import BeyondBox.MovingSupports.Geometric
public import BeyondBox.MovingSupports.Family
public import BeyondBox.MovingSupports.Determinant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generic parameters, constructible properties and Pluecker coordinates
-/

@[expose] public section

noncomputable section

open Finset Filter Real Matrix
open scoped Classical

namespace BeyondBox.MovingSupports

namespace SupportSystem

variable {P Y : Type} {S : SupportSystem P Y}

/-- Each fixed geometric cut of lower dimension is avoided eventually. -/
def DenseSequence (S : SupportSystem P Y) (t : ℕ → P) (z : Y) : Prop :=
  (∀ i, t i ∈ S.points z) ∧ ∀ K V, S.Cover z K V → ∀ᶠ i in atTop, t i ∉ V

theorem dense_subsequence (S : SupportSystem P Y) (t : ℕ → P) :
    ∃ (u : ℕ → ℕ) (z : Y), StrictMono u ∧ S.DenseSequence (t ∘ u) z := by
  let F (r : ℕ) := ∃ y, S.dim y = r ∧ ∃ᶠ i in atTop, t i ∈ S.points y
  have he : ∃ r, F r := ⟨_, S.ambient, rfl,
    (Eventually.of_forall fun i ↦ S.full (t i)).frequently⟩
  obtain ⟨z,hz,hz'⟩ := Nat.find_spec he
  obtain ⟨u,hu,hu'⟩ := extraction_of_frequently_atTop hz'
  refine ⟨u,z,hu,hu',?_⟩
  intro K V hv
  obtain ⟨s,_,hdim,hcov⟩ := hv
  have h (y : Y) (hy : y ∈ s) : ∀ᶠ i in atTop, t i ∉ S.points y :=
    not_frequently.mp fun hf ↦ Nat.find_min he ((hdim y hy).2.trans_eq hz)
      ⟨y,rfl,hf⟩
  filter_upwards [hu.tendsto_atTop.eventually ((eventually_all_finset s).mpr h)]
    with i hi hmem
  obtain ⟨y,hy,hy'⟩ := hcov (t (u i)) (hu' i) hmem
  exact hi y hy hy'

/-- A finite union of locally closed pieces on an irreducible parameter
variety. Each closed set is either the full parameter variety or has
a lower-dimensional decomposition. -/
def Constructible (S : SupportSystem P Y) (z : Y) (W : Set P) : Prop :=
  ∃ s : Finset (Set P × Set P),
    (∀ x ∈ S.points z, x ∈ W ↔ ∃ v ∈ s, x ∈ v.1 ∧ x ∉ v.2) ∧
    ∀ v ∈ s, (S.points z ⊆ v.1 ∨ ∃ K, S.Cover z K v.1) ∧
             (S.points z ⊆ v.2 ∨ ∃ K, S.Cover z K v.2)

theorem DenseSequence.shrink {t : ℕ → P} {z : Y} {W : Set P} (ht : S.DenseSequence t z)
    (hw : S.Constructible z W) (hf : ∃ᶠ i in atTop, t i ∈ W) :
    ∃ K V, S.Cover z K V ∧ (∀ x ∈ S.points z, x ∉ V → x ∈ W) ∧
      ∀ᶠ i in atTop, t i ∉ V := by
  obtain ⟨s,hs,hs'⟩ := hw
  have h (v : Set P × Set P) (hv : v ∈ s) :
      ∀ᶠ i in atTop, t i ∈ v.1 → S.points z ⊆ v.1 := by
    rcases (hs' v hv).1 with he | ⟨K,hK⟩
    · exact Eventually.of_forall fun _ _ ↦ he
    exact (ht.2 _ _ hK).mono fun _ hi hin ↦ (hi hin).elim
  obtain ⟨i,hi,hi'⟩ := (hf.and_eventually ((eventually_all_finset s).mpr h)).exists
  obtain ⟨v,hv,hv',hv''⟩ := (hs _ (ht.1 i)).mp hi
  rcases (hs' v hv).2 with he | ⟨K,hK⟩
  · exact (hv'' (he (ht.1 i))).elim
  exact ⟨K,v.2,hK,fun x hx hx' ↦ (hs x hx).mpr ⟨v,hv,hi' v hv hv' hx,hx'⟩,
    ht.2 _ _ hK⟩

end SupportSystem

/-- A common span dimension can be fixed before choosing parameters. -/
theorem constant_dimension (d : ℕ → ℕ) (D : ℕ) (h : ∀ i, d i ≤ D) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ r, ∀ i, d (u i) = r := by
  have hf : ∃ r, ∃ᶠ i in atTop, d i = r := by
    by_contra hn
    have ht (r : ℕ) (_ : r ∈ range (D+1)) : ∀ᶠ i in atTop, ¬ d i = r :=
      not_frequently.mp fun hr ↦ hn ⟨r,hr⟩
    obtain ⟨i,hi⟩ := ((eventually_all_finset _).mpr ht).exists
    exact hi _ (mem_range.mpr (Nat.lt_succ_iff.mpr (h i))) rfl
  obtain ⟨r,hr⟩ := hf
  obtain ⟨u,hu,he⟩ := extraction_of_frequently_atTop hr
  exact ⟨u,hu,r,he⟩

/-- Each Pluecker coordinate of a basis drawn from the sample satisfies
the stated logarithmic estimate, including zero coordinates. -/
theorem minor_height {J I : Type} [Fintype I] [DecidableEq I]
    (v : I → J → ℤ) (cols : I → J) {X C : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C)
    (hv : ∀ i j, |(v i j : ℝ)| ≤ X^C) :
    log (max 1 |((Matrix.of fun i j ↦ v i (cols j)).det : ℝ)|) ≤
      log (Fintype.card (Equiv.Perm I)) + Fintype.card I * (C*log X) := by
  have h : 0 < X := zero_lt_one.trans_le hX
  have h1 : (1:ℝ) ≤ Fintype.card (Equiv.Perm I) := by exact_mod_cast Fintype.card_pos
  have h2 := one_le_pow₀ (one_le_rpow hX hC) (n := Fintype.card I)
  refine (log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le
    (one_le_mul_of_one_le_of_one_le h1 h2) (det_bound _ (fun i j ↦ hv i (cols j))))).trans_eq ?_
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow h]

end BeyondBox.MovingSupports
