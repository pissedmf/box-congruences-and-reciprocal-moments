module

public import BeyondBox.FieldParameters.Asymptotic

/-!
# Producing both pointwise partitions from residue labels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

/-- Encode a residue pair modulo q by an integer in [0,q²).
The box comprises nonzero unbranched vectors of height at most P. -/
structure Chart (ν : Type*) where
  q : ℕ
  pos : 0 < q
  J : Finset ℕ
  range : J ⊆ Finset.range (q ^ 2)
  charge : ℕ → ℝ
  positive : ∀ i ∈ J, 0 < charge i
  code : ν → ℕ
  box : Finset ν

namespace Chart
variable {τ ν X : Type*} {θ T D : ℝ} {k d : ℕ} {A : Parameters τ ν}
    {G : Region θ} {F : Local X}

def progression (C : Chart ν) (A : Parameters τ ν) (T : ℝ) (i : ℕ) : Finset ν :=
  C.box.filter fun v ↦ C.code v = i ∧ A.delta v ≤ T ^ A.degree * C.charge i

def ratio (C : Chart ν) (A : Parameters τ ν) (i : ℕ) : ℝ :=
  C.charge i ^ (2 / A.degree)

def classes (C : Chart ν) (A : Parameters τ ν) (G : Region θ) (T : ℝ) : Classes ν where
  q := C.q
  pos := C.pos
  J := C.J
  card := (card_le_card C.range).trans_eq (card_range _)
  vectors := C.progression A T
  area := fun i ↦ G.area T (C.ratio A i)

/-- The integer labels record the partial correction on each accepted
primitive class. Only an unrestricted lattice estimate is supplied. -/
structure IntegralReadings (C : Chart ν) (A : Parameters τ ν) (G : Region θ)
    (T D : ℝ) (k d : ℕ) : Prop where
  primitive_box : ∀ v, v ∈ A.signedBox T ↔ v ∈ C.box ∧ A.content v = 1
  content : ∀ v ∈ C.box, C.code v ∈ C.J →
    0 < A.content v ∧ (A.content v : ℝ) ≤ P T ∧ (A.content v).Coprime C.q
  test : ∀ v ∈ A.signedBox T, C.code v ∈ C.J ↔ accepts A.bad (A.K (A.repr v)) k d
  correction : ∀ v ∈ A.signedBox T, C.code v ∈ C.J → A.Q v k = C.charge (C.code v)
  davenport : ∀ i ∈ C.J, Davenport (C.progression A T i) A.content C.q (P T)
    (G.area T (C.ratio A i)) D

variable {C : Chart ν}

theorem lattice (hT : 1 ≤ T) (H : C.IntegralReadings A G T D k d) :
    (C.classes A G T).Lattice (A.signedBox T) A.content T D (fun v ↦ A.latticeTest T v k d) := by
  refine ⟨?_, ?_, H.davenport, ?_, ?_⟩
  · intro i hi v hv
    obtain ⟨hb, he, _⟩ := mem_filter.mp hv
    exact H.content v hb (he.symm ▸ hi)
  · intro i hi
    have hr : 0 < C.ratio A i := Real.rpow_pos_of_pos (C.positive i hi) _
    exact ⟨G.area_nonneg hT hr, G.area_box hT hr⟩
  · intro i _ v hv hg
    exact (H.primitive_box v).mpr ⟨(mem_filter.mp hv).1, hg⟩
  · intro v hv
    obtain ⟨hb, hg⟩ := (H.primitive_box v).mp hv
    change A.latticeTest T v k d = ∑ i ∈ C.J, if v ∈ C.progression A T i ∧
      A.content v = 1 then (1:ℝ) else 0
    have hf (i : ℕ) : (if v ∈ C.progression A T i ∧ A.content v = 1 then (1:ℝ) else 0) =
        if C.code v = i then (if A.delta v ≤ T ^ A.degree * C.charge i then 1 else 0) else 0 := by
      simp only [progression, mem_filter, hb, hg, true_and, and_true]
      split_ifs <;> tauto
    simp_rw [hf]
    rw [sum_ite_eq]
    unfold Parameters.latticeTest test
    by_cases h : C.code v ∈ C.J
    · rw [ite_eq_left h, ite_eq_left ((H.test v hv).mp h), Parameters.value, H.correction v hv h]
    · rw [ite_eq_right h, ite_eq_right (mt (H.test v hv).mpr h)]

/-- A simultaneous labelling by the Chinese remainder theorem.
Each digit condition and each mass assertion pertains to one prime. -/
structure LocalReadings (C : Chart ν) (A : Parameters τ ν) (F : Local X)
    (S : Finset Nat.Primes) (n k d : ℕ) where
  label : (S → X) → ℕ
  digit : ℕ → Nat.Primes → X → Prop
  one_prime : ∀ i ∈ C.J, ∀ p ∈ S,
    F.mean p n (fun x ↦ if digit i p x then 1 else 0) = Classes.mass C.q p
  crt : ∀ x ∈ F.sample S n, ∀ i ∈ C.J, label x = i ↔ ∀ p : S, digit i p.val (x p)
  test : ∀ x ∈ F.sample S n, label x ∈ C.J ↔ accepts A.bad (F.excess S n x) k d
  correction : ∀ x ∈ F.sample S n, label x ∈ C.J →
    F.partialR S n A.bad x k = C.ratio A (label x)

theorem cylinder {S : Finset Nat.Primes} {n : ℕ} (H : C.LocalReadings A F S n k d)
    (G : Region θ) (T : ℝ) :
    Nonempty ((C.classes A G T).Cylinder F S n
      (fun x ↦ areaTest F S n A.bad G T x k d)) := by
  refine ⟨⟨H.digit, H.one_prime, ?_⟩⟩
  intro x hx
  have he (i : ℕ) (hi : i ∈ C.J) :
      G.area T (C.ratio A i) * (∏ p : S, if H.digit i p.val (x p) then (1:ℝ) else 0) =
      if H.label x = i then G.area T (C.ratio A i) else 0 := by
    by_cases hh : H.label x = i
    · rw [ite_eq_left hh, prod_eq_one (fun p _ ↦ ite_eq_left ((H.crt x hx i hi).mp hh p)), mul_one]
    · obtain ⟨p, hp⟩ := not_forall.mp (mt (H.crt x hx i hi).mpr hh)
      rw [ite_eq_right hh, prod_eq_zero (mem_univ p) (ite_eq_right hp), mul_zero]
  change areaTest F S n A.bad G T x k d =
    ∑ i ∈ C.J, G.area T (C.ratio A i) * ∏ p : S, if H.digit i p.val (x p) then (1:ℝ) else 0
  rw [sum_congr rfl he, sum_ite_eq]
  unfold areaTest test
  by_cases h : H.label x ∈ C.J
  · rw [ite_eq_left h, ite_eq_left ((H.test x hx).mp h)]
    exact congrArg (G.area T) (H.correction x hx h)
  · rw [ite_eq_right h, ite_eq_right (mt (H.test x hx).mpr h)]

end Chart

end BeyondBox.FieldParameters
