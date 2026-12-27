module

public import BeyondBox.DigitPath.Marks

/-!
# All late convergents pass the six reduced multiplier tests
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open BeyondBox.ApproxPath

variable {f : ℕ → ℕ} {bad : Bad}

theorem marked_hit (h : law32.Valid f) (n : ℕ) {j : ℤ} (hj : j ∈ signs)
    (bad : Bad) (hb : residue (j*rat f n) ∈ capped bad (j*rat f n:ℚ).den) :
    Hit f (test32 bad (j*rat f n:ℚ).den) := by
  let r := rat f n
  let u := (j*r:ℚ)
  let q := u.den
  let k := u.num / u.den
  let i : Label := (j,residue u,k)
  have hi : i ∈ marks bad q :=
    mem_product.mpr ⟨hj,mem_product.mpr ⟨hb,shift_bound hj (h.rat_unit n)⟩⟩
  have he : (centre q i:ℝ) = (r:ℝ) := by
    have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast (sign_info hj).1
    have hu := split_integer u
    change ((((residue u:ℚ)/u.den + (u.num / u.den:ℤ))/j:ℚ):ℝ) = (r:ℝ)
    push_cast
    rw [← hu]
    change ((j*r:ℚ):ℝ)/j = _
    rw [Rat.cast_mul,Rat.cast_intCast,mul_div_cancel_left₀ _ hj']
  have hp : 0 < q := u.den_pos
  have hq : q ≤ r.den := (den_dilate hj r).1
  have hh {m : ℕ} (hm : q ≤ (rat f m).den) : |value f - (rat f m:ℝ)| ≤ 1/(q:ℝ)^2 :=
    (h.approx m).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _))
  apply (hit32_iff bad q f).mpr
  refine ⟨i,hi,?_⟩
  rw [he]
  refine (abs_sub_le _ (value f) _).trans ?_
  rw [abs_sub_comm _ (value f)]
  exact (add_le_add (hh (h.den_lower q)) (hh (m:=n) hq)).trans (by rw [← add_div]; norm_num)

/-- A threshold in the *original* denominator works simultaneously for all six signs. -/
theorem eventually_pass (h : law32.Valid f)
    (hbad : ∀ᶠ q : ℕ in atTop, ((bad q).card:ℝ) ≤ (q:ℝ)^(0.805:ℝ))
    (hf : {q | Hit f (test32 bad q)}.Finite) :
    ∃ Q : ℕ, ∀ n, Q ≤ (rat f n).den → ∀ j ∈ signs,
      residue (j*rat f n) ∉ bad (j*rat f n:ℚ).den := by
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨K,hK⟩ := eventually_atTop.mp (capped_eventually hbad)
  refine ⟨4*(M+K+1),?_⟩
  intro n hn j hj hb
  have hd := (den_dilate hj (rat f n)).2
  have hc := hK (j*rat f n:ℚ).den (by omega)
  rw [← hc] at hb
  have ht : (j*rat f n:ℚ).den ≤ M := hM (marked_hit h n hj bad hb)
  omega

end BeyondBox.DigitPath
