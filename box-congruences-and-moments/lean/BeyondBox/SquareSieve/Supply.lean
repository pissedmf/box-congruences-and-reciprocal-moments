module

public import BeyondBox.SquareSieve.Survivors

/-!
# Distinct squarefree remainders and the limiting lower exponent
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron

/-- The multiplicity proposition is about triples. The square factor is
allowed to vary throughout a repeated fibre. -/
def Repetitions (P a : ℕ) (κ : ℝ) : Prop :=
  ∃ K : ℕ, ∀ᶠ H : ℝ in atTop, ∀ n : ℕ, ∀ T : Finset Triple,
    (∀ x ∈ T, suitable P a κ H x ∧ ∃ q : ℕ, (q : ℝ) ≤ 8 * H ^ κ ∧
      -R x.1 x.2.1 x.2.2 = (n : ℤ) * (q : ℤ) ^ 2) → T.card ≤ K

def label (z : Quad) := remainder z.1 z.2

variable {P a : ℕ} {H κ : ℝ} {U : Finset Quad}

theorem injective_projection (hu : ∀ z ∈ U, Point P a H κ z.1 z.2) :
    Set.InjOn (@Prod.snd ℕ Triple) (↑U : Set Quad) := by
  rintro ⟨q,x⟩ hx ⟨r,y⟩ hy (hxy : x = y)
  subst y
  have hq := hu (q,x) hx
  have hr := hu (r,x) hy
  have he : remainder q x * q ^ 2 = remainder r x * r ^ 2 := by
    exact_mod_cast hq.eq.symm.trans hr.eq
  have he' := square_unique (hq.clean.squarefree hq.eq) (hr.clean.squarefree hr.eq)
    (hq.primes.squarefree hq.sep).ne_zero (hr.primes.squarefree hr.sep).ne_zero he
  exact Prod.ext he' rfl

theorem labelled_count (hu : ∀ z ∈ U, Point P a H κ z.1 z.2)
    {K : ℕ} (hK : ∀ n : ℕ, ∀ T : Finset Triple,
      (∀ x ∈ T, suitable P a κ H x ∧ ∃ q : ℕ, (q : ℝ) ≤ 8 * H ^ κ ∧
        -R x.1 x.2.1 x.2.2 = (n : ℤ) * (q : ℤ) ^ 2) → T.card ≤ K) :
    U.card ≤ (U.image label).card * K := by
  have hM : Set.MapsTo label ↑U ↑(U.image label) := fun _ h => mem_image_of_mem _ h
  calc
    _ = ∑ n ∈ U.image label, (U.filter (fun z => label z = n)).card :=
      card_eq_sum_card_fiberwise hM
    _ ≤ ∑ _ ∈ U.image label, K := by
      refine sum_le_sum fun n _ => ?_
      have hsub : U.filter (fun z => label z = n) ⊆ U := filter_subset _ _
      rw [← card_image_of_injOn ((injective_projection hu).mono (show
        ↑(U.filter (fun z => label z = n)) ⊆ (↑U : Set Quad) from hsub))]
      apply hK n
      intro x hx
      obtain ⟨⟨q,y⟩, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hu', he⟩ := mem_filter.mp hy
      have hp := hu _ hu'
      refine ⟨⟨q,hp⟩,q,(hp.primes.bounds (zero_lt_one.trans hp.large)).2,?_⟩
      rw [← he]
      exact hp.eq
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- All constants and cutoffs may depend on the fixed choice of κ. -/
structure Setup (a : ℕ) (κ : ℝ) where
  S : Samples
  w : Weight
  P : ℕ
  c : ℝ
  l : ℝ
  hP : 200 ≤ P
  hc : 0 < c
  hl : 0 < l
  support : Weighted S w κ
  estimate : ClassEstimate S w κ l c
  repetitions : Repetitions P a κ
  tail : ∀ δ : ℝ, 0 < δ → δ < l / 3 → δ < (3 / 8) / 2 → Tail S P a κ δ

theorem Setup.distinct (pnt : PNT15) (ha : a = 1 ∨ a = 3)
    (hk : 5 / 4 < κ) (hk' : κ < 25 / 16) (d : Setup a κ) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      ∃ s : Finset ℕ, (∀ n ∈ s, Realized a n ∧ (n : ℝ) ≤ C * H ^ (9 - 2 * κ)) ∧
        A * H ^ (5 - κ) / Real.log H ^ 3 ≤ s.card := by
  obtain ⟨δ, hδ, hl, hd⟩ := choose_sieve d.hl
  obtain ⟨A, hA, hsurv⟩ := many_survivors pnt d.support d.estimate d.hc hk hk' d.hP hδ hl hd
    (d.tail δ hδ hl hd)
  obtain ⟨K,hK⟩ := d.repetitions
  refine ⟨A / (K + 1), 7200, by positivity, by norm_num, ?_⟩
  filter_upwards [hsurv, survives d.support hk d.P a δ, hK] with H hsize hmem hrep
  let u := survivors d.S d.P a κ δ H
  refine ⟨u.image label, ?_, ?_⟩
  · intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have hp := hmem z hz
    exact ⟨⟨z.1,z.2,hp.admissible d.hP ha hk'⟩, hp.size.2⟩
  · have hle : (u.card : ℝ) ≤ ((u.image label).card : ℝ) * (K + 1) := by
      exact_mod_cast (labelled_count hmem hrep).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ K))
    calc
      _ = A * H ^ (5 - κ) / Real.log H ^ 3 / (K + 1) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hsize.trans hle)

/-- The controlled-square lower bound, with all residue, tail and
multiplicity inputs visible in the setup. -/
theorem supply (pnt : PNT15) (ha : a = 1 ∨ a = 3)
    (setup : ∀ κ : ℝ, 3 / 2 < κ → κ < 25 / 16 → Nonempty (Setup a κ)) :
    Supply (Realized a) (fun n => n) (55 / 94) := by
  refine change_scale (by norm_num : (25 / 16 : ℝ) < 9 / 2) choose_ratio fun κ hk hk' => ?_
  obtain ⟨d⟩ := setup κ hk hk'
  exact d.distinct pnt ha (by linarith) hk'

end BeyondBox.SquareSieve
