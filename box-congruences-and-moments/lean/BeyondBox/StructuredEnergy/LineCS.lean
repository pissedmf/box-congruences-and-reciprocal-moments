module

public import BeyondBox.StructuredEnergy.Weights

/-!
# Cauchy--Schwarz for a family of lines with bounded direction multiplicities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] {A B S : Finset K}
  {n b d : ℕ} {M R : ℝ}

def FewRepeats (S : Finset K) (L : K → Finset (Option K × K)) (b : ℕ) : Prop :=
  ∀ a, ((S.sigma L).filter fun x => x.2.1 = a).card ≤ b

private theorem bounded_sum {ι κ : Type*} [DecidableEq κ] {T : Finset ι}
    {f : ι → κ} {w : κ → ℝ} (hf : ∀ a, (fibre T f a).card ≤ b)
    (hw : ∑ a ∈ T.image f, (w a)^2 ≤ R) :
    ∑ x ∈ T, w (f x) ≤ Real.sqrt (T.card * ((b:ℝ) * R)) := by
  have he : ∑ x ∈ T, (w (f x)) ^ 2 ≤ b * R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
    rw [← sum_fiberwise_of_maps_to' (s := T) (t := T.image f)
      (fun _ => mem_image_of_mem f) (fun a => (w a)^2), mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf a)) (sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℝ) T 1 (fun x => w (f x))

theorem sum_lines {L : K → Finset (Option K × K)} (hs : S.card ≤ n)
    (hd : ∀ z ∈ S, (L z).card ≤ d) (hb : FewRepeats S L b)
    (h₁ : ((diff A).mulEnergy (diff A) : ℝ) ≤ M)
    (h₂ : ((diff B).mulEnergy (diff B) : ℝ) ≤ M) :
    (∑ z ∈ S, ∑ ℓ ∈ L z, weight A B n ℓ.1) ≤
      Real.sqrt (n * (d:ℝ) * (b * (2 * (n:ℝ)^2 + M))) := by
  let f := fun x : Sigma (fun _ : K => Option K × K) => x.2.1
  have hrep : ∀ a, (fibre (S.sigma L) f a).card ≤ b := hb
  have ht : (S.sigma L).card ≤ n * d := by
    rw [card_sigma]
    apply (sum_le_sum hd).trans
    simpa using Nat.mul_le_mul_right d hs
  have hm : 0 ≤ M := le_trans (by positivity) h₁
  have h := bounded_sum hrep (weight_sq _ n h₁ h₂)
  rw [sum_sigma] at h
  apply h.trans
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end BeyondBox.StructuredEnergy
