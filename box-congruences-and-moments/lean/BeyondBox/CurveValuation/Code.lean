module

public import BeyondBox.CurveValuation.Gauss
public import BeyondBox.Size.Field
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bounded-degree polynomial representatives of the limit field
-/

@[expose] public section

noncomputable section

open Filter Polynomial BeyondBox.Size BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

/-- A Gauss presentation of the given sequence of scaled fields. The
finite orders already include division by the contact length. -/
structure Tape {ι : Type} (U : Stream ι) where
  A : ∀ i, Subfield (U.F i)
  z : U.Terms
  m : ι → ℕ
  positive : ∀ i, 0 < m i
  unit : ∀ i, (U.D i).Exact (z i) 0
  v : ∀ i, Value (A i)
  test : ∀ i (p : Polynomial (A i)) (t : ℝ),
    (U.D i).high (aeval (z i) p) t ↔ ∀ n, (v i).high (p.coeff n) t

variable {ι : Type} {U : Stream ι}

namespace Tape

variable (T : Tape U)

abbrev Raw := ∀ i, Polynomial (T.A i)

def write : T.Raw →+* U.Terms where
  toFun p i := aeval (T.z i) (p i)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_add' _ _ := funext fun _ => map_add _ _ _

def Short (p : T.Raw) (c : ℝ) :=
  ∀ᶠ i in U.l, ((p i).natDegree : ℝ) ≤ c * T.m i

def bounded : Subring T.Raw where
  carrier := {p | (∃ c, 0 ≤ c ∧ T.Short p c) ∧ T.write p ∈ U.moderate}
  zero_mem' := ⟨⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩,
    by rw [map_zero]; exact U.moderate.zero_mem⟩
  one_mem' := ⟨⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩,
    by rw [map_one]; exact U.moderate.one_mem⟩
  neg_mem' := by
    rintro p ⟨⟨c,hc,hp⟩,h⟩
    refine ⟨⟨c,hc,?_⟩,by rw [map_neg]; exact U.moderate.neg_mem h⟩
    filter_upwards [hp] with i hi
    simpa using hi
  add_mem' := by
    rintro p q ⟨⟨c,hc,hp⟩,h⟩ ⟨⟨d,hd,hq⟩,g⟩
    refine ⟨⟨c+d,add_nonneg hc hd,?_⟩,by rw [map_add]; exact U.moderate.add_mem h g⟩
    filter_upwards [hp,hq] with i hi hj
    rw [Pi.add_apply,add_mul]
    have h₁ := (natDegree_add_le (p i) (q i)).trans (max_le
      (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    exact (show (((p i+q i).natDegree):ℝ) ≤
      (p i).natDegree+(q i).natDegree by exact_mod_cast h₁).trans (add_le_add hi hj)
  mul_mem' := by
    rintro p q ⟨⟨c,hc,hp⟩,h⟩ ⟨⟨d,hd,hq⟩,g⟩
    refine ⟨⟨c+d,add_nonneg hc hd,?_⟩,by rw [map_mul]; exact U.moderate.mul_mem h g⟩
    filter_upwards [hp,hq] with i hi hj
    rw [Pi.mul_apply,add_mul]
    exact (show (((p i*q i).natDegree):ℝ) ≤
      (p i).natDegree+(q i).natDegree by exact_mod_cast natDegree_mul_le).trans
      (add_le_add hi hj)

abbrev Code := ↥T.bounded

def token : T.Code →+* U.Ring :=
  (T.write.comp T.bounded.subtype).codRestrict U.moderate (fun p => p.property.2)

def decode : T.Code →+* U.Limit := U.take.comp T.token

def read (i : ι) : T.Code →+* Polynomial (T.A i) :=
  (Pi.evalRingHom _ i).comp T.bounded.subtype

def base (i : ι) (p : T.Code) := ((T.v i).gauss 0).v (T.read i p)

def length (i : ι) := (T.m i:ℝ)

theorem pos (i : ι) : 0 < T.length i := Nat.cast_pos.mpr (T.positive i)

theorem degree (p : T.Code) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in U.l, ((T.read i p).natDegree:ℝ) ≤ c * T.length i :=
  p.property.1

theorem test_read (i : ι) (p : T.Code) (t : ℝ) :
    (U.D i).high (U.read i (T.token p)) t ↔
      (T.read i p ≠ 0 → t ≤ T.base i p) := by
  refine (T.test i (T.read i p) t).trans ?_
  constructor
  · intro h hn
    obtain ⟨n,hc,he⟩ := (T.v i).selected 0 hn
    rw [base,he,mul_zero,add_zero]
    exact h n hc
  intro h n hc
  have hn : T.read i p ≠ 0 := fun hz => hc (by rw [hz,coeff_zero])
  have ht := (T.v i).upper 0 n hc
  rw [mul_zero,add_zero] at ht
  exact (h hn).trans ht

theorem null {p : T.Code} (h : T.decode p = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in U.l, T.read i p ≠ 0 → t ≤ T.base i p := by
  obtain ⟨t,ht,hs⟩ := (show T.token p ∈ U.null from Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact ⟨t,ht,hs.mono fun i hi => (T.test_read i p t).mp hi⟩

theorem small {p : T.Code} (h : T.decode p ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in U.l, T.read i p ≠ 0 ∧ T.base i p < t := by
  have hn : T.token p ∉ U.null := fun hm => h (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  filter_upwards [U.unit (T.token p) hn t ht] with i hi
  rw [T.test_read,not_forall] at hi
  obtain ⟨hn',he⟩ := hi
  exact ⟨hn',lt_of_not_ge he⟩

theorem tends {p : T.Code} (h : T.decode p ≠ 0) :
    Tendsto (fun i => T.base i p) U.l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    filter_upwards [U.at_level (T.token p) (show t/2 < 0 by linarith),T.small h one_pos] with i hi hg
    exact (show t < t/2 by linarith).trans_le ((T.test_read i p _).mp hi hg.1)
  intro t ht
  exact (T.small h ht).mono fun _ hi => hi.2

end Tape

end BeyondBox.CurveValuation
