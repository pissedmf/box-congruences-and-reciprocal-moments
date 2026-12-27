module

public import BeyondBox.CurveValuation.Code

/-!
# The field of fractions admitting bounded polynomial representatives
-/

@[expose] public section

noncomputable section

open Filter Polynomial BeyondBox.Size BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι}

namespace Tape

variable (T : Tape U)


/-- No reduced form is required. Product identities will hold modulo
the positive-order ideal independently of this choice. -/
def field : Subfield U.Limit where
  carrier := {x | ∃ p q : T.Code, T.decode q ≠ 0 ∧ T.decode p = x * T.decode q}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨p,q,hq,hp⟩ ⟨a,b,hb,ha⟩
    refine ⟨p*b+a*q,q*b,by rw [map_mul]; exact mul_ne_zero hq hb,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,hp,ha]
    ring
  mul_mem' := by
    rintro x y ⟨p,q,hq,hp⟩ ⟨a,b,hb,ha⟩
    refine ⟨p*a,q*b,by rw [map_mul]; exact mul_ne_zero hq hb,?_⟩
    rw [map_mul,map_mul,hp,ha]
    ring
  neg_mem' := by
    rintro x ⟨p,q,hq,hp⟩
    exact ⟨-p,q,hq,by rw [map_neg,hp,neg_mul]⟩
  inv_mem' := by
    rintro x ⟨p,q,hq,hp⟩
    by_cases hx : x = 0
    · exact ⟨0,1,by simp,by simp [hx]⟩
    exact ⟨q,p,by rw [hp]; exact mul_ne_zero hx hq,by rw [hp,inv_mul_cancel_left₀ hx]⟩

def Bounded (b : ι → ℕ) := ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in U.l, (b i:ℝ) ≤ c * T.length i

variable {T} {b : ι → ℕ}

def shift (hb : T.Bounded b) : T.Code :=
  ⟨fun i => X^b i, by
    obtain ⟨c,hc,h⟩ := hb
    refine ⟨⟨c,hc,?_⟩,?_⟩
    · filter_upwards [h] with i hi
      simpa only [natDegree_X_pow,Tape.length] using hi
    intro t ht
    refine Eventually.of_forall fun i => ?_
    change (U.D i).high (aeval (T.z i) (X^(b i) : Polynomial (T.A i))) t
    rw [map_pow,aeval_X]
    exact (U.D i).lower ((T.unit i).pow (b i)).high (by simpa using ht.le)⟩

theorem shift_read (hb : T.Bounded b) (i : ι) : T.read i (shift hb) = X^(b i) := rfl

theorem shift_token (hb : T.Bounded b) (i : ι) :
    U.read i (T.token (shift hb)) = T.z i ^ b i := by
  change aeval (T.z i) (X^(b i) : Polynomial (T.A i)) = _
  rw [map_pow,aeval_X]

theorem shift_ne (hb : T.Bounded b) : T.decode (shift hb) ≠ 0 := by
  intro h
  obtain ⟨t,ht,he⟩ := T.null h
  obtain ⟨i,hi⟩ := he.exists
  have hg := (T.test_read _ _ _).mpr hi
  rw [shift_token] at hg
  have hc := ((T.unit i).pow (b i)).bound hg
  exact ht.not_ge (by simpa using hc)

theorem represent (hb : T.Bounded b) {y : U.Ring} {c : ℝ}
    {R : ∀ i, Polynomial (T.A i) → Prop}
    (h : ∀ᶠ i in U.l, ∃ p : Polynomial (T.A i),
      U.read i y = aeval (T.z i) p / T.z i ^ b i ∧
        (p.natDegree:ℝ) ≤ c * T.length i ∧ R i p) :
    ∃ p : T.Code, T.decode p = U.take y * T.decode (shift hb) ∧
      ∀ᶠ i in U.l, ((T.read i p).natDegree:ℝ) ≤ c * T.length i ∧ R i (T.read i p) := by
  let S (i : ι) (p : Polynomial (T.A i)) :=
    U.read i y = aeval (T.z i) p / T.z i ^ b i ∧
      (p.natDegree:ℝ) ≤ c * T.length i ∧ R i p
  let a (i : ι) := if hs : ∃ p, S i p then hs.choose else 0
  have ha : ∀ᶠ i in U.l, S i (a i) := by
    filter_upwards [h] with i hi
    unfold a
    split
    · exact Exists.choose_spec ‹_›
    exact False.elim (‹¬ ∃ p, S i p› hi)
  let w := y * T.token (shift hb)
  have he : ∀ᶠ i in U.l, T.write a i = U.read i w := by
    filter_upwards [ha] with i hi
    dsimp only [w]
    rw [map_mul,shift_token]
    exact ((eq_div_iff (pow_ne_zero _ (T.unit i).nz)).mp hi.1).symm
  have hm : a ∈ T.bounded := by
    refine ⟨⟨max 0 c,le_max_left _ _,?_⟩,?_⟩
    · filter_upwards [ha] with i hi
      exact hi.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (T.pos i).le)
    intro t ht
    filter_upwards [he,U.at_level w ht] with i hi hj
    rwa [hi]
  refine ⟨⟨a,hm⟩,?_,ha.mono fun _ hi => hi.2⟩
  change U.take _ = U.take _ * U.take _
  rw [← map_mul,U.eq]
  refine ⟨1,one_pos,?_⟩
  filter_upwards [he] with i hi
  change (U.D i).high (T.write a i - U.read i w) 1
  rw [hi,sub_self]
  exact (U.D i).zero _

theorem belongs (hb : T.Bounded b) {y : U.Ring} {c : ℝ}
    (h : ∀ᶠ i in U.l, ∃ p : Polynomial (T.A i),
      U.read i y = aeval (T.z i) p / T.z i ^ b i ∧
        (p.natDegree:ℝ) ≤ c * T.length i) : U.take y ∈ T.field := by
  obtain ⟨p,hp,_⟩ := represent (y := y) (c := c) (R := fun _ _ => True) hb
    (h.mono fun _ hi => by simpa using hi)
  exact ⟨p,shift hb,shift_ne hb,hp⟩

end Tape

end BeyondBox.CurveValuation
