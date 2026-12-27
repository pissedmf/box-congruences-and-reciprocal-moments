module

public import BeyondBox.ApproxPath.Uniform

/-!
# A single exponent choice for all fixed nonzero dilates
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

variable {δ η γ : ℝ} {S : Set ℝ} {p : Profile}

theorem choose_profile (hd : 0 < δ) (he : 0 < η) :
    ∃ k : ℕ, (2-δ)*(fullProfile k).a < 1 ∧ (2-δ)*(fullProfile k).b ≤ η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (4/δ) (2/η))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ hd] at h₁
  rw [div_lt_iff₀ he] at h₂
  have hp : (0:ℝ) < k+4 := by positivity
  refine ⟨k,?_,?_⟩
  · change (2-δ)*(1/2 + 1/((k:ℝ)+4)) < 1
    field_simp
    linarith
  · change (2-δ)*(1/((k:ℝ)+4)) ≤ η
    field_simp
    linarith

theorem uniform_of_passes (hend : EndBound) (hd : 0 < δ) (he : 0 < η)
    (h₁ : (2-δ)*p.a < 1) (h₂ : (2-δ)*p.b ≤ η)
    (hp : ∀ α ∈ S, ∀ j : ℤ, j ≠ 0 → Passes p α γ j) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ α ∈ S, ∀ j : ℤ, j ≠ 0 → ∀ C : ℝ, 1 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ N : ℕ in atTop, ∀ q M K a : ℕ, 0 < q → a ∈ units q →
      (N:ℝ)/C ≤ M → (M:ℝ) ≤ C*N → (q:ℝ) ≤ (N:ℝ)^(2-δ) → (N:ℝ)^η ≤ K →
      (∃ k : ℤ, |j*α-(a:ℝ)/q-k| ≤ (q:ℝ)^(-2+γ)) →
      |E q a M N K| ≤ B*(N:ℝ)^(-ν) := by
  obtain ⟨ν,hν,hv⟩ := exists_between (show 0 < min p.g (min (1/2) (min (δ/2) (η/2))) by
    have := p.hg
    positivity)
  simp only [lt_min_iff] at hv
  refine ⟨ν,hν,?_⟩
  intro α hα j hj C hC
  have hc := zero_lt_one.trans_le hC
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hp α hα j hj)
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hend C ν hC hν,eventually_gt_atTop (0:ℕ),eventually_ge_atTop Q,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    grow (A:=C) (show 2-δ < 2 by linarith) zero_lt_one,grow (A:=C) h₁ zero_lt_one]
    with N hN hn hNQ hcN hsize htest
  intro q M K a hq ha hm hm' hs hk hclose
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn'' := zero_lt_one.trans_le hn'
  rw [one_mul,Real.rpow_two] at hsize
  rw [one_mul,Real.rpow_one] at htest
  have hmn : q ≤ M*N := by
    have hmC := (div_le_iff₀ hc).mp hm
    have hh : C*(q:ℝ) ≤ C*((M:ℝ)*N) := by
      linarith only [mul_le_mul_of_nonneg_left hs hc.le,hsize,
        mul_le_mul_of_nonneg_right hmC hn''.le]
    exact_mod_cast (le_of_mul_le_mul_left hh hc)
  by_cases hsmall : q ≤ N ∨ q ≤ K
  · have hkp : 0 < K := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn'' η).trans_le hk)
    exact from_end hC (by linarith) hn hq hm
      ((Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 2*ν ≤ η)).trans hk)
      (hs.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))) hsmall
      (hN M K q a hm hm' hkp hq hmn (units_coprime ha))
  push Not at hsmall
  exact central hC hn hsmall.1 hsmall.2 ha (hQ q (hNQ.trans hsmall.1.le) a hclose)
    hm hm' hk hs hcN htest.le h₂ hv.1.le

theorem uniform (hend : EndBound)
    (h : ∀ k : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ α ∈ S, ∀ j : ℤ, j ≠ 0 → Passes (fullProfile k) α γ j) :
    Uniform S := by
  intro δ η hd he
  obtain ⟨k,h₁,h₂⟩ := choose_profile hd he
  obtain ⟨γ,hg,hp⟩ := h k
  obtain ⟨ν,hν,hu⟩ := uniform_of_passes hend hd he h₁ h₂ hp
  exact ⟨γ,ν,hg,hν,hu⟩

end BeyondBox.ApproxPath
