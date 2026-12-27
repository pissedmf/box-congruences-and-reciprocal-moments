module

public import BeyondBox.FieldParameters.Chart
public import BeyondBox.FieldParameters.Digits
public import BeyondBox.FieldParameters.Rows

/-!
# Joint integer labels from one-prime data
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

/-- The same system of local digits is read on primitive integer vectors
and on finite independent samples. -/
structure Register (ν X : Type*) where
  Z : Modulus
  H : Predicates Z
  vector : ν → Z.Tuple
  row : ∀ p : Z.U, ℕ → X → Z.Pair p.val
  box : Finset ν

namespace Register
variable {τ ν X : Type*} {θ T D : ℝ} {k d B : ℕ} {A : Parameters τ ν}
    {G : Region θ} (E : Register ν X)

def chart (B k d : ℕ) : Chart ν where
  q := E.Z.q
  pos := E.Z.pos
  J := E.Z.labels (E.H.valid B k d)
  range := E.Z.labels_range _
  charge := fun i ↦ E.H.amount B k (E.Z.decode i)
  positive := fun _ _ ↦ E.H.amount_pos _ _ _
  code := fun v ↦ E.Z.encode (E.vector v)
  box := E.box

def region (A : Parameters τ ν) (T : ℝ) (k : ℕ) (z : E.Z.Tuple) :=
  E.box.filter fun v ↦ E.vector v = z ∧ A.delta v ≤ T ^ A.degree * E.H.amount A.bad k z

theorem progression (A : Parameters τ ν) (T : ℝ) (k d : ℕ) (z : E.Z.Tuple) :
    (E.chart A.bad k d).progression A T (E.Z.encode z) = E.region A T k z := by
  ext v
  simp only [Chart.progression, chart, region, mem_filter, E.Z.injective.eq_iff, E.Z.decode_encode]

structure Integer (A : Parameters τ ν) (G : Region θ) (T D : ℝ) (k d : ℕ) : Prop where
  box : ∀ v, v ∈ A.signedBox T ↔ v ∈ E.box ∧ A.content v = 1
  scale : ∀ v ∈ E.box, 0 < A.content v ∧ (A.content v : ℝ) ≤ P T
  prim : ∀ v ∈ E.box, ∀ p : E.Z.U,
    E.H.primitive p (E.vector v p) ↔ ¬ p.val.val ∣ A.content v
  exactAt : ∀ v ∈ A.signedBox T, ∀ p : E.Z.U, p.val.val ∣ A.bad*k →
    (E.H.exactAt p (E.vector v p) ↔
      (A.K (A.repr v)).factorization p.val.val = k.factorization p.val.val)
  deep : ∀ v ∈ A.signedBox T, ∀ p : E.Z.U, p.val.val ∣ d →
    (E.H.deep p (E.vector v p) ↔ 1 ≤ (A.K (A.repr v)).factorization p.val.val)
  charge : ∀ v ∈ A.signedBox T, (∀ p : E.Z.U, p.val.val ∣ A.bad*k →
    E.H.exactAt p (E.vector v p)) → A.Q v k = E.H.amount A.bad k (E.vector v)
  davenport : ∀ z, E.H.valid A.bad k d z → Davenport (E.region A T k z) A.content
    E.Z.q (P T) (G.area T ((E.H.amount A.bad k z) ^ (2/A.degree))) D

theorem integer_labels (hq : E.Z.q = A.bad * k ^ 3 * d ^ 2) (hk : 0 < k) (hd : μ d ≠ 0)
    (R : E.Integer A G T D k d) :
    (E.chart A.bad k d).IntegralReadings A G T D k d := by
  refine ⟨R.box, ?_, ?_, ?_, ?_⟩
  · intro v hv hi
    have h := (E.Z.mem_labels (E.H.valid A.bad k d) (E.vector v)).mp hi
    refine ⟨(R.scale _ hv).1, (R.scale _ hv).2, Nat.Coprime.symm (Nat.coprime_of_dvd ?_)⟩
    intro p hp hq'
    let u : E.Z.U := ⟨⟨p, hp⟩, (E.Z.support _).mpr hq'⟩
    exact (R.prim v hv u).mp (h.2 u).1
  · intro v hv
    refine (E.Z.mem_labels (E.H.valid A.bad k d) (E.vector v)).trans ?_
    refine E.H.valid_iff hq hk hd (A.pos _) (E.vector v) ?_ (R.exactAt v hv) (R.deep v hv)
    intro p
    obtain ⟨hb, hc⟩ := (R.box v).mp hv
    rw [R.prim v hb, hc]
    exact fun hh ↦ p.val.property.ne_one (Nat.dvd_one.mp hh)
  · intro v hv hi
    have h := (E.Z.mem_labels (E.H.valid A.bad k d) (E.vector v)).mp hi
    rw [R.charge _ hv (fun p ↦ (h.2 p).2.1)]
    exact congrArg (E.H.amount A.bad k) (E.Z.decode_encode _).symm
  · intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    rw [E.progression, Chart.ratio]
    simp only [chart, E.Z.decode_encode]
    exact R.davenport z (mem_filter.mp hz).2

end Register

end BeyondBox.FieldParameters

/-! ## Evaluation of the finite sample on a fixed prime support -/

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

variable {X : Type*} {F : Local X} {S : Finset Nat.Primes} {n : ℕ}

/-- On the finite independent sample the valuation of K at p recovers
the exponent in precisely the p-th row. -/
theorem sample_valuation (D : DepthRows F) {x : S → X} (hx : x ∈ F.sample S n) (p : S) :
    (F.excess S n x).factorization p.val.val = D.depth p.val n (x p) := by
  have hp (u : S) := F.sample_mem S n hx u
  rw [Local.excess, Nat.factorization_prod (fun u _ ↦ (F.pos _ _ _ (hp u)).1.ne'),
    sum_apply, sum_eq_single_of_mem p (mem_univ p)]
  · rw [D.excess _ _ _ (hp p), p.val.property.factorization_pow, Finsupp.single_eq_same]
  · intro u _ he
    rw [D.excess _ _ _ (hp u), u.val.property.factorization_pow, Finsupp.single_apply]
    exact ite_eq_right (fun h ↦ he (Subtype.ext (Subtype.ext h.symm)))

namespace Register
variable {τ ν : Type*} {k d : ℕ} {A : Parameters τ ν} (E : Register ν X)

/-- All tests and masses needed from the finite rows are at a single
prime, without any joint independence or distribution hypothesis. -/
structure Prime (A : Parameters τ ν) (D : DepthRows F) (n k d : ℕ) : Prop where
  prim : ∀ p : E.Z.U, ∀ x ∈ F.rows p.val n, E.H.primitive p (E.row p n x)
  mass : ∀ p : E.Z.U, ∀ z, E.H.primitive p z →
    F.mean p.val n (fun x ↦ if E.row p n x = z then 1 else 0) =
      1 / (E.Z.size p.val : ℝ) ^ 2
  exactAt : ∀ p : E.Z.U, p.val.val ∣ A.bad*k → ∀ x ∈ F.rows p.val n,
    E.H.exactAt p (E.row p n x) ↔ D.depth p.val n x = k.factorization p.val.val
  deep : ∀ p : E.Z.U, p.val.val ∣ d → ∀ x ∈ F.rows p.val n,
    E.H.deep p (E.row p n x) ↔ 1 ≤ D.depth p.val n x
  charge : ∀ p : E.Z.U, p.val.val ∣ A.bad*k → ∀ x ∈ F.rows p.val n,
    E.H.exactAt p (E.row p n x) →
      F.R p.val n x = E.H.charge p (E.row p n x) ^ (2 / A.degree)

def restrict (hS : E.Z.U ⊆ S) (n : ℕ) (x : S → X) : E.Z.Tuple :=
  fun p ↦ E.row p n (x ⟨p.val, hS p.property⟩)

def compatible (n i : ℕ) (p : Nat.Primes) (x : X) : Prop :=
  ∀ hp : p ∈ E.Z.U, E.row ⟨p,hp⟩ n x = E.Z.decode i ⟨p,hp⟩

variable {D : DepthRows F}

theorem row_valid (R : E.Prime A D n k d) (hq : E.Z.q = A.bad * k ^ 3 * d ^ 2)
    (hk : 0 < k) (hd : μ d ≠ 0) (hS : E.Z.U ⊆ S)
    (x : S → X) (hx : x ∈ F.sample S n) :
    E.H.valid A.bad k d (E.restrict hS n x) ↔ accepts A.bad (F.excess S n x) k d := by
  let j : E.Z.U → S := fun p ↦ ⟨p.val, hS p.property⟩
  have hp (p : E.Z.U) := F.sample_mem S n hx (j p)
  refine E.H.valid_iff hq hk hd (F.excess_pos S n hx) _ (fun p ↦ R.prim p _ (hp p)) ?_ ?_
  · intro p hb
    change E.H.exactAt p (E.row p n (x (j p))) ↔
      (F.excess S n x).factorization (j p).val.val = k.factorization p.val.val
    rw [sample_valuation D hx]
    exact R.exactAt p hb _ (hp p)
  · intro p hb
    change E.H.deep p (E.row p n (x (j p))) ↔ 1 ≤ (F.excess S n x).factorization (j p).val.val
    rw [sample_valuation D hx]
    exact R.deep p hb _ (hp p)

theorem row_mass (R : E.Prime A D n k d) (i : ℕ) (hi : i ∈ (E.chart A.bad k d).J)
    (p : Nat.Primes) :
    F.mean p n (fun x ↦ if E.compatible n i p x then 1 else 0) = Classes.mass E.Z.q p := by
  by_cases hp : p ∈ E.Z.U
  · let u : E.Z.U := ⟨p,hp⟩
    have he (x : X) : E.compatible n i p x ↔ E.row u n x = E.Z.decode i u :=
      ⟨fun h ↦ h hp, fun h _ ↦ h⟩
    have hv := (E.Z.of_label (good := E.H.valid A.bad k d) hi).2
    simp_rw [he]
    rw [Classes.mass, factor, ite_eq_left ((E.Z.support p).mp hp)]
    exact R.mass u _ (hv.2 u).1
  · have he (x : X) : E.compatible n i p x := fun h ↦ (hp h).elim
    have hn := mt (E.Z.support p).mpr hp
    simp only [Local.mean, he, ↓reduceIte, mul_one, D.total, Classes.mass, factor, hn,
      Nat.factorization_eq_zero_of_not_dvd hn, pow_zero, Nat.cast_one, one_pow, div_one]
    rw [primitiveMass, Real.rpow_neg (by positivity), Real.rpow_two, one_div]

end Register

end BeyondBox.FieldParameters
