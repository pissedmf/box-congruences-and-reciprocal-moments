module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import BoxMoments.Discrepancy.Chart
public import BoxMoments.Birational.Divisors

/-!
# Independent curve projections and the canonical height on the normal cover
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.NewDiscriminant

section

open Finset

/-- A coordinate on each curve is taken over the generic field of the
parameter and hyperplane. Finiteness of the ordering map accounts for the
algebraicity assertion. The relative dimension prescribes the transcendence degree. -/
structure Projections (s n k : ℕ) where
  K : Type
  L : Type
  [base : Field K]
  [ext : Field L]
  [algebra : Algebra K L]
  coord : Fin s × Fin n → L
  finite : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range coord)) L
  dimension : Algebra.trdeg K L = k

attribute [instance] Projections.base Projections.ext Projections.algebra

variable {s n k : ℕ}

/-- One can choose all projections simultaneously. Every coordinate has the
same required lower height bound, even if the sites have different heights. -/
theorem Projections.select (P : Projections s n k) :
    ∃ a : Fin k → Fin s × Fin n, IsTranscendenceBasis P.K (P.coord ∘ a) := by
  obtain ⟨U,hU,hbasis⟩ := isAlgebraic_iff_exists_isTranscendenceBasis_subset.mp P.finite
  let : Fintype U := ((Set.finite_range P.coord).subset hU).fintype
  have hcard : Fintype.card U = k := by
    have hc := hbasis.cardinalMk_eq_trdeg.trans P.dimension
    rw [Cardinal.mk_fintype] at hc
    exact_mod_cast hc
  let e : Fin k ≃ U := (Fintype.equivFinOfCardEq hcard).symm
  choose a ha using fun j : Fin k => show ∃ z, P.coord z = (e j).val from hU (e j).property
  have he : P.coord ∘ a = (Subtype.val : U → P.L) ∘ e := funext ha
  refine ⟨a,?_⟩
  rw [he]
  exact hbasis.comp_equiv e

end

section

open Finset BoxMoments BoxMoments.Discrepancy

variable {I U : Type}

/-- Orders at prime divisors on the chosen normal component. The local
different in characteristic zero has order e - 1. -/
structure Ramification (I : Type) where
  e : I → ℕ
  positive : ∀ i, 0 < e i
  downstairs : I → ℤ
  upstairs : I → ℤ
  different : ∀ i, upstairs i = (e i : ℤ) * downstairs i + (e i - 1 : ℤ)

namespace Ramification

variable (R : Ramification I)

/-- Pullback of the downstairs log canonical divisor with the reduced branch locus. -/
def logPull (i : I) : ℤ :=
  (R.e i : ℤ) * (R.downstairs i + if 1 < R.e i then 1 else 0)

/-- Pullback of B - Δ. -/
def adjustment (i : I) : ℤ := if 1 < R.e i then 1 else 0

theorem canonical : R.logPull - R.adjustment = R.upstairs := by
  ext i
  rw [Pi.sub_apply,logPull,adjustment,R.different]
  by_cases he : 1 < R.e i
  · simp only [he,ite_true]
    ring
  have h : R.e i = 1 := le_antisymm (le_of_not_gt he) (R.positive i)
  simp [h]

end Ramification

/-- The regular determinant of the remaining morphism is allowed to vanish
at exceptional primes. The ordinary blowup determinant itself is computed
by BoxMoments. -/
structure Differential (m : ℕ) (E : I → Bool) (up target : I → ℤ) where
  prime : I → Prime
  J : ∀ i, (prime i).K
  chart : ∀ i, Chart (prime i) m (E i) (J i)
  residual : ∀ i, (prime i).R
  reads : ∀ i, (prime i).v (J i * (prime i).φ (residual i)) = ↑(up i - target i)

theorem Differential.effective {m : ℕ} {E : I → Bool} {up target : I → ℤ}
    (D : Differential m E up target) : 0 ≤ (up - target) - m • (multiplicity ∘ E) := by
  intro i
  simp only [Pi.zero_apply,Pi.sub_apply,nsmul_eq_mul]
  apply sub_nonneg.mpr
  have hh := (D.chart i).bound.trans
    (le_add_of_nonneg_right ((D.prime i).regular (D.residual i)))
  rw [← AddValuation.map_mul,D.reads,WithTop.coe_le_coe] at hh
  exact hh

/-- Height rules for the Q-Cartier divisors used on the normal component.
Individual prime divisors need not be Q-Cartier. Norms in the effective
case group the absolute local terms over each rational place. -/
structure Absolute (U I : Type) where
  height : (I → ℤ) → (U → ℝ) → Prop
  zero : height 0 0
  add : ∀ {D E h g}, height D h → height E g → height (D + E) (h + g)
  neg : ∀ {D h}, height D h → height (-D) (-h)
  sectionMetric : ∀ {D h}, height D h → 0 ≤ D →
    ∃ S : Birational.Section U, ∃ C : ℝ, ∀ z, |S.effective.height z - h z| ≤ C

namespace Absolute

variable (A : Absolute U I) {D E : I → ℤ} {h g : U → ℝ}

theorem sub (hD : A.height D h) (hE : A.height E g) : A.height (D - E) (h - g) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact A.add hD (A.neg hE)

theorem power (hD : A.height D h) (m : ℕ) : A.height (m • D) (m • h) := by
  induction m with
  | zero => simpa using A.zero
  | succ m ih => rw [succ_nsmul,succ_nsmul]; exact A.add ih hD

theorem sum {J : Type} [Fintype J] {D : J → I → ℤ} {h : J → U → ℝ}
    (hD : ∀ j, A.height (D j) (h j)) : A.height (∑ j, D j) (∑ j, h j) := by
  suffices H : ∀ S : Finset J, A.height (∑ j ∈ S, D j) (∑ j ∈ S, h j) from H univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using A.zero
  | @insert j S hj ih => rw [sum_insert hj,sum_insert hj]; exact A.add (hD j) ih

theorem lower (hD : A.height D h) (he : 0 ≤ D) : ∃ C : ℝ, ∀ z, -C ≤ h z := by
  obtain ⟨S,B,hB⟩ := A.sectionMetric hD he
  obtain ⟨C,_,hC⟩ := S.effective.partial_height
  refine ⟨B+C,fun z => ?_⟩
  have hz := hC z ∅
  rw [sum_empty] at hz
  linarith only [hz,(abs_le.mp (hB z)).2]

end Absolute

end

section

open Finset BoxMoments.Discrepancy

variable {U : Type} {s n k m d N : ℕ}

/-- The two height readings at an irreducible cycle, over the field of the lift. -/
structure Conjugates (s n : ℕ) (h : U → Fin s → ℝ)
    (canonical : Fin s × Fin n → U → ℝ) where
  descentError : ℝ
  orbitError : ℝ
  descent : ∀ z i, |h z i - ∑ j, canonical (i,j) z| ≤ descentError
  orbit : ∀ z i j j', |canonical (i,j) z - canonical (i,j') z| ≤ orbitError

theorem Conjugates.coordinate {h : U → Fin s → ℝ} {f : Fin s × Fin n → U → ℝ}
    (C : Conjugates s n h f) (hn : 0 < n) :
    ∃ B : ℝ, ∀ z (a : Fin s × Fin n), h z a.1 / n - B ≤ f a z := by
  refine ⟨C.descentError / n + C.orbitError,?_⟩
  rintro z ⟨i,j⟩
  have hs : ∑ j', f (i,j') z ≤ ∑ _j' : Fin n, (f (i,j) z + C.orbitError) :=
    sum_le_sum fun j' _ => sub_le_iff_le_add'.mp (abs_le.mp (C.orbit z i j' j)).2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  change h z i / n - _ ≤ f (i,j) z
  rw [← sub_sub,← sub_div,sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  linarith only [hs,(abs_le.mp (C.descent z i)).2]

/-- Data on a normal ordering component. The three kinds of target factor
carry their individual heights. The differential is read only for a
generically finite projection. A zero-dimensional projective factor can
be assigned the zero divisor with constant zero height. -/
structure Cover (s n k m d N : ℕ) (logK correction exceptional parameter dual : U → ℝ)
    (h : U → Fin s → ℝ) where
  I : Type
  H : Absolute U I
  R : Ramification I
  logHeight : H.height R.logPull logK
  correctionHeight : H.height R.adjustment correction
  E : I → Bool
  exceptionalHeight : H.height (multiplicity ∘ E) exceptional
  parameterClass : I → ℤ
  dualClass : I → ℤ
  parameterHeight : H.height parameterClass parameter
  dualHeight : H.height dualClass dual
  projection : Projections s n k
  curveClass : Fin s × Fin n → I → ℤ
  curve : Fin s × Fin n → U → ℝ
  curveHeight : ∀ j, H.height (curveClass j) (curve j)
  orbits : Conjugates s n h curve
  determinant : ∀ a : Fin k → Fin s × Fin n,
    IsTranscendenceBasis projection.K (projection.coord ∘ a) →
    Differential m E R.upstairs
      ((∑ i, curveClass (a i)) - (d + 1) • parameterClass - (N + 1) • dualClass)

/-- The parameter and hyperplane are paid for once. Each selected curve
contributes its share of the lower site height. -/
theorem Cover.lower {logK correction exceptional parameter dual : U → ℝ}
    {h : U → Fin s → ℝ} (C : Cover s n k m d N logK correction exceptional parameter dual h)
    (hn : 0 < n) :
    ∃ B : ℝ, ∀ z L, (∀ j, L ≤ h z j) →
      (m : ℝ) * exceptional z + ((k : ℝ) / n) * L ≤
        logK z - correction z + ((d : ℝ) + 1) * parameter z + ((N : ℝ) + 1) * dual z + B := by
  obtain ⟨a,ha⟩ := C.projection.select
  have hK := C.H.sub C.logHeight C.correctionHeight
  rw [C.R.canonical] at hK
  have hV := C.H.sub
    (C.H.sub (C.H.sum (D := fun i => C.curveClass (a i)) (h := fun i => C.curve (a i))
      (fun i => C.curveHeight (a i))) (C.H.power C.parameterHeight (d + 1)))
    (C.H.power C.dualHeight (N + 1))
  have hD := C.H.sub (C.H.sub hK hV) (C.H.power C.exceptionalHeight m)
  obtain ⟨B,hB⟩ := C.H.lower hD (C.determinant a ha).effective
  obtain ⟨A,hA⟩ := C.orbits.coordinate hn
  refine ⟨B + k*A,fun z L hL => ?_⟩
  have hz := hB z
  simp only [Pi.sub_apply] at hz
  rw [Finset.sum_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply] at hz
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hz
  have hs : ∑ _i : Fin k, (L / n - A) ≤ ∑ i, C.curve (a i) z :=
    sum_le_sum fun i _ =>
      (sub_le_sub (div_le_div_of_nonneg_right (hL (a i).1) (Nat.cast_nonneg n)) le_rfl).trans
        (hA z (a i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [div_eq_mul_inv L] at hs
  rw [div_eq_mul_inv (k : ℝ)]
  linarith only [hs,hz]

end

end BeyondBox.NewDiscriminant
