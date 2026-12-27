module

public import BeyondBox.CommonFrequency.Phase
public import BeyondBox.CommonFrequency.Period

/-!
# One maximal inverse sum on each reduced modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q T U M : ℕ} {D : ℝ} [NeZero T]

def band (U M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (U+1) ×ˢ range (U+1) ×ˢ range (M+1)).filter fun p => p.1 ≤ p.2.1

theorem band_mem {l u m : ℕ} :
    (l,u,m) ∈ band U M ↔ l ≤ u ∧ u ≤ U ∧ m ≤ M := by
  simp only [band,mem_filter,mem_product,mem_range]
  omega

theorem band_nonempty (U M : ℕ) : (band U M).Nonempty :=
  ⟨(0,0,0),band_mem.mpr ⟨le_rfl,Nat.zero_le _,Nat.zero_le _⟩⟩

def peak (Q z U M : ℕ) (t : ZMod T) : ℝ :=
  (band U M).sup' (band_nonempty U M) fun a =>
    energy (sites Q z a.1 a.2.1 a.2.2) (point T z) (fun _ => 1) t

theorem peak_ge {l u m : ℕ} (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M)
    (Q z : ℕ) (t : ZMod T) :
    energy (sites Q z l u m) (point T z) (fun _ => 1) t ≤ peak Q z U M t :=
  le_sup' (f := fun a : ℕ × ℕ × ℕ =>
    energy (sites Q z a.1 a.2.1 a.2.2) (point T z) (fun _ => 1) t)
    (band_mem.mpr ⟨hl,hu,hm⟩)

theorem peak_nonneg (Q z U M : ℕ) (t : ZMod T) : 0 ≤ peak Q z U M t :=
  (sq_nonneg _).trans (peak_ge (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) Q z t)

theorem peak_le {z : ℕ} (t : ZMod T) {B : ℝ}
    (h : ∀ l u m : ℕ, l ≤ u → u ≤ U → m ≤ M →
      energy (sites Q z l u m) (point T z) (fun _ => 1) t ≤ B) : peak Q z U M t ≤ B := by
  refine sup'_le _ _ (fun ⟨l,u,m⟩ ha => ?_)
  obtain ⟨hl,hu,hm⟩ := band_mem.mp ha
  exact h l u m hl hu hm

theorem peak_neg (Q z U M : ℕ) (t : ZMod T) : peak Q z U M (-t) = peak Q z U M t := by
  have he (s : Finset (ℕ × ℕ)) :
      energy s (point T z) (fun _ => 1) (-t) = energy s (point T z) (fun _ => 1) t := by
    simp only [energy,one_mul,mul_neg,← conj_char,← map_sum,Complex.norm_conj]
  unfold peak
  simp only [he]

omit [NeZero T] in
theorem reduced_point {z : ℕ} (hT : T ∣ Q) {i : ℕ × ℕ} (hi : i ∈ sites Q z 0 U M) :
    point T z i * ((z+i.2 : ℕ) : ZMod T) = i.1 := by
  have hc := (mem_filter.mp (mem_product.mp hi).2).2.coprime_dvd_right hT
  rw [point,mul_assoc,mul_comm _ ((↑(z+i.2) : ZMod T)),
    ZMod.coe_mul_inv_eq_one _ hc,mul_one]

theorem peak_profile (hd : Loss q D) (hT : T ∣ Q) (hu : M ≤ U) (hU : U ≤ q) (z : ℕ) :
    ∑ t : ZMod T, peak Q z U M t ≤ 4 * D^5 * U * M * ((T:ℝ)+2*U*M) := by
  have hf := hd.logs (q+1) (loss_room q)
  have hT'' : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  let s := sites Q z 0 U M
  let p := point T z
  have hc : collisions s p (fun _ => 1) ≤
      2 * M * (D * (2 * U + 4 * U ^ 2 * M / (T : ℝ))) := by
    refine translated_collisions (z : ZMod T) s p (sites_bound Q z U M) ?_ hu
      (fun j hj => hd.small (((mem_Icc.mp hj).2.trans hu).trans hU))
    intro i hi j hj e
    rw [← Nat.cast_add,← Nat.cast_add,← reduced_point hT hi,← reduced_point hT hj]
    unfold p at e
    rw [e]
    ring
  have hb := maximal_sum s p (idx (q+1)) (loc (q+1)) (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ => le_rfl) (by simp)
  have hm (t : ZMod T) (_ : t ∈ univ) : peak Q z U M t ≤
      maximal s p (idx (q+1)) (loc (q+1)) (fun _ => 1) t :=
    peak_le t fun _ _ _ hl hu' hm' => sites_energy _ _ _ hl hu' hm'
      (Nat.lt_succ_of_le hU) (Nat.lt_succ_of_le (hu.trans hU)) Q z
  refine ((sum_le_sum hm).trans hb).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (fee_nn _) hf 4)
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (collisions_nn _ _ _ (fun _ => zero_le_one)))
    (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem peak_total (hd : Loss q D) (hT : T ∣ Q) (hQ : 0 < Q)
    (hu : M ≤ U) (hU : U ≤ q) (hprod : U*M ≤ 2*Q) (z : ℕ) :
    ∑ t : ZMod T, peak Q z U M t ≤ 20 * D^5 * Q * U * M := by
  have hT' : (T : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hT
  have hp : (U:ℝ)*M ≤ 2*Q := by exact_mod_cast hprod
  have hn := hd.nn
  have h : (T:ℝ)+2*U*M ≤ 5*Q := by linarith
  exact (peak_profile hd hT hu hU z).trans
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))


end BeyondBox.CommonFrequency
