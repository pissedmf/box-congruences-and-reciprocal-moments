module

public import BeyondBox.CurveValuation.Fractions

/-!
# Exact representatives for polynomial expressions in the geometric input
-/

@[expose] public section

noncomputable section

open Filter Polynomial BeyondBox.Size BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι}

namespace Tape

variable (T : Tape U)

/-- Exact bounded representatives on the individual fibres. In contrast
to T.field, the ratio identity precedes passage to the residue field. -/
def samples : Subring U.Ring where
  carrier := {x | ∃ p q : T.Code, T.decode q ≠ 0 ∧ T.token p = x * T.token q}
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

theorem take_sample {y : U.Ring} (hy : y ∈ T.samples) : U.take y ∈ T.field := by
  obtain ⟨p,q,hq,hp⟩ := hy
  exact ⟨p,q,hq,by change U.take (T.token p) = _; rw [hp,map_mul]; rfl⟩

variable {T} {b : ι → ℕ}

theorem sample (hb : T.Bounded b) {y : U.Ring} {c : ℝ}
    (h : ∀ i, ∃ p : Polynomial (T.A i),
      U.read i y = aeval (T.z i) p / T.z i ^ b i ∧
        (p.natDegree:ℝ) ≤ c * T.length i) : y ∈ T.samples := by
  choose a ha hd using h
  have he : T.write a = (y * T.token (shift hb) : U.Ring).val := by
    funext i
    change _ = U.read i (y * T.token (shift hb))
    rw [map_mul,shift_token]
    exact ((eq_div_iff (pow_ne_zero _ (T.unit i).nz)).mp (ha i)).symm
  have hg : a ∈ T.bounded := by
    refine ⟨⟨max 0 c,le_max_left _ _,Eventually.of_forall fun i => ?_⟩,?_⟩
    · exact (hd i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (T.pos i).le)
    rw [he]
    exact Subtype.property _
  exact ⟨⟨a,hg⟩,shift hb,shift_ne hb,Subtype.ext he⟩

theorem sample_poly {J : Type} (x : J → U.Ring) (hx : ∀ j, x j ∈ T.samples)
    (p : MvPolynomial J ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom U.Ring) x p ∈ T.samples := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.eval₂Hom_C]
    exact intCast_mem _ z
  | add p q hp hq => rw [map_add]; exact T.samples.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.eval₂Hom_X']
    exact T.samples.mul_mem hp (hx i)

end Tape

end BeyondBox.CurveValuation
