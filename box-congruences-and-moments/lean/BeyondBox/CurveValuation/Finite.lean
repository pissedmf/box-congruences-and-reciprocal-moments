module

public import BeyondBox.CurveValuation.Embeddings
public import BeyondBox.CurveValuation.Samples

/-!
# Polynomial representatives of all geometric inputs
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Jet BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance moduleIntFinite : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Geometric

variable (H : FibreFamily.Sequence U d N γ)

theorem poles : (tape H).Bounded H.b := by
  refine ⟨1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  rw [one_mul]
  exact Nat.cast_le.mpr (H.poles i)

theorem scaled_poles (k : ℕ) : (tape H).Bounded (fun i => k * H.b i) :=
  ⟨k,Nat.cast_nonneg _,Eventually.of_forall fun i => by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (H.poles i)) (Nat.cast_nonneg _)⟩

theorem scaled_tends (k : ℕ) :
    Tendsto (fun i => ((k * H.b i:ℕ):ℝ)/(tape H).length i) U.l (𝓝 0) := by
  have ht := H.tendsto.const_mul (k:ℝ)
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i => by dsimp only; rw [Nat.cast_mul,mul_div_assoc]; rfl)

theorem point_sample (j : Fin 2) : H.source.coordinate j ∈ (tape H).samples := by
  apply Tape.sample (poles H) (c := 3)
  intro i
  obtain ⟨p,hp,hd,_,_⟩ := ((H.site i).point_band j).descend (H.z i)
    (a := 0) (by simp)
  refine ⟨p,?_,?_⟩
  · change ((H.site i).cleared (H.z i)).point j = aeval (H.z i) p / H.z i ^ H.b i
    rw [hp,eval_add,eval_mul,eval_pow,eval_X]
    have hz := pow_ne_zero (H.b i) (H.gauss i).exact_z.nz
    change ((H.site i).base j : Polynomial (U.F i)).eval (H.z i) / H.z i ^ H.b i +
      ((H.site i).motion j).move.eval (H.z i) = _
    field_simp
  change (p.natDegree:ℝ) ≤ 3 * H.m i
  have hb := H.poles i
  exact_mod_cast (show p.natDegree ≤ 3 * H.m i by omega)

theorem power_band (i : ι) (b : ℕ) :
    Band (U.D i) (H.A i) (X^b) 0 b := by
  constructor
  · intro k
    rw [coeff_X_pow]
    split
    · exact (H.A i).one_mem
    exact (H.A i).zero_mem
  · intro k
    rw [coeff_X_pow,neg_zero]
    split
    · exact (U.D i).one
    exact (U.D i).zero _
  exact (natDegree_X_pow b).le

variable (Q : ∀ i, Control (H.site i))

def complexity (d : ℕ) (e : Exponent) := d + 3 + (e 0+e 1)

theorem scalar_data (e : Exponent) (i : ι) :
    ∃ p : Polynomial (H.A i),
      U.read i (H.scalar Q e) = aeval (H.z i) p / H.z i ^ ((d+1)*H.b i) ∧
      (p.natDegree:ℝ) ≤ complexity d e * (tape H).length i ∧
      ∀ n, ((tape H).v i).high (p.coeff n) (-((H.b i:ℝ)/H.m i)) := by
  have h := ((Q i).coefficients e).mul ((power_band H i (H.b i)).pow (e 0+e 1))
  rw [mul_zero,add_zero,mul_one_div] at h
  obtain ⟨p,hp,hd,_,hv⟩ := h.descend (H.z i) (a := 0) (by simp)
  refine ⟨p,?_,?_,fun n => (coefficient H i _ _).mp (hv n)⟩
  · rw [hp,eval_mul,eval_pow,eval_pow,eval_X]
    rfl
  have hb := H.poles i
  have ht : p.natDegree ≤ complexity d e * H.m i := by
    unfold complexity
    nlinarith [Nat.mul_le_mul_left d hb,Nat.mul_le_mul_left (e 0+e 1) hb]
  change (p.natDegree:ℝ) ≤ complexity d e * H.m i
  exact_mod_cast ht

theorem scalar_sample (e : Exponent) : H.scalar Q e ∈ (tape H).samples := by
  apply Tape.sample (scaled_poles H (d+1)) (c := complexity d e)
  intro i
  obtain ⟨p,hp,hd,_⟩ := scalar_data H Q e i
  exact ⟨p,hp,hd⟩

end Geometric

end BeyondBox.CurveValuation
