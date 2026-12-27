module

public import BeyondBox.ApproxPath.Finite
public import BeyondBox.ApproxPath.Tests

/-!
# Uniformity in the initial lengths for nearby fractions
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

/-- Uniformity in all reduced representatives close to a fixed dilate of the coefficient. -/
def Passes (p : Profile) (α γ : ℝ) (j : ℤ) : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ a : ℕ,
    (∃ k : ℤ, |j*α-(a:ℝ)/q-k| ≤ (q:ℝ)^(-2+γ)) → a ∉ p.raw q

def Six (p : Profile) (α γ : ℝ) := ∀ j ∈ signs, Passes p α γ j

/-- Uniformity after fixing aspect bounds and a nonzero dilate. -/
def Uniform (S : Set ℝ) : Prop :=
  ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ γ ν : ℝ, 0 < γ ∧ 0 < ν ∧
    ∀ α ∈ S, ∀ j : ℤ, j ≠ 0 → ∀ C : ℝ, 1 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ N : ℕ in atTop, ∀ q M K a : ℕ, 0 < q → a ∈ units q →
      (N:ℝ)/C ≤ M → (M:ℝ) ≤ C*N → (q:ℝ) ≤ (N:ℝ)^(2-δ) → (N:ℝ)^η ≤ K →
      (∃ k : ℤ, |j*α-(a:ℝ)/q-k| ≤ (q:ℝ)^(-2+γ)) →
      |E q a M N K| ≤ B*(N:ℝ)^(-ν)

variable {p : Profile} {N M K a q : ℕ} {δ η C ν : ℝ}

theorem units_coprime (ha : a ∈ units q) : IsCoprime (a:ℤ) (q:ℤ) := by
  have hc := (mem_filter.mp ha).2.symm
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change (a:ℤ).natAbs.gcd ((q:ℤ).natAbs) = 1
  simpa using hc

theorem pass_E (p : Profile) (ha : a ∈ units q) (h : a ∉ p.raw q)
    (hq : 0 < q)
    (hx : M ∈ band (q^3) ((q:ℝ)^p.a)) (hy : N ∈ band (q^3) ((q:ℝ)^p.a))
    (hz : K ∈ band (q^3) ((q:ℝ)^p.b)) :
    |E q a M N K| ≤ (q:ℝ)^(-p.g) := by
  have hm := (band_mem.mp hx).1
  have hn := (band_mem.mp hy).1
  have hk := (band_mem.mp hz).1
  have hD : 0 < D q M N K := by unfold D; positivity
  rw [E,div_sub_one hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD]
  exact p.pass ha h hx hy hz

/-- At either end q ≤ N or q ≤ K, the preliminary pointwise estimate
already gives the required saving. -/
theorem from_end (hC : 1 ≤ C) (hv : 2*ν ≤ 1) (hn : 0 < N) (hq : 0 < q)
    (hm : (N:ℝ)/C ≤ M) (hk : (N:ℝ)^(2*ν) ≤ K) (hsize : (q:ℝ) ≤ (N:ℝ)^(2-2*ν))
    (hend : q ≤ N ∨ q ≤ K)
    (he : |E q a M N K| ≤ (N:ℝ)^ν * (N + K + (N:ℝ)^2 / q) / D q M N K) :
    |E q a M N K| ≤ 3*C*(N:ℝ)^(-ν) := by
  have hc := zero_lt_one.trans_le hC
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hm' := (div_pos hp hc).trans_le hm
  have hk' := (Real.rpow_pos_of_pos hp _).trans_le hk
  have hq' : (0:ℝ) < q := by positivity
  have hD : 0 < D q M N K := by unfold D; positivity
  have h₁ : (N:ℝ)^(2*ν)*q ≤ N*(K:ℝ) := by
    rcases hend with h | h
    · rw [mul_comm]
      exact mul_le_mul (by exact_mod_cast h) hk (by positivity) hp.le
    · have hn'' : (N:ℝ)^(2*ν) ≤ N :=
        (Real.rpow_le_rpow_of_exponent_le hn' hv).trans_eq (Real.rpow_one _)
      exact mul_le_mul hn'' (by exact_mod_cast h) hq'.le hp.le
  have h₂ : (N:ℝ)^(2*ν)*q ≤ (N:ℝ)^2 := by
    rw [Real.rpow_sub hp,Real.rpow_two,le_div_iff₀ (by positivity)] at hsize
    rwa [mul_comm]
  have hh : (N:ℝ)^(2*ν) * (N+K+(N:ℝ)^2/q) ≤ 3*C*D q M N K := by
    rw [D]
    have ht := (div_le_iff₀ hc).mp hm
    have hu : (N:ℝ)^(2*ν) * ((N:ℝ)*q+K*q+(N:ℝ)^2) ≤ 3*C*(M*N*K) := by
      linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,mul_le_mul_of_nonneg_right h₂ hk'.le,
        mul_le_mul_of_nonneg_right hk (sq_nonneg (N:ℝ)),
        mul_le_mul_of_nonneg_right ht (show 0 ≤ (N:ℝ)*K by positivity)]
    rw [← mul_div_assoc,le_div_iff₀ hq',mul_assoc,add_mul,div_mul_cancel₀ _ hq'.ne']
    linarith only [hu]
  refine he.trans ?_
  rw [div_le_iff₀ hD,Real.rpow_neg hp.le,mul_right_comm (3*C),← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  rw [show 2*ν = ν+ν by ring,Real.rpow_add hp] at hh
  linarith only [hh]

theorem central (hC : 1 ≤ C) (hn : 0 < N) (hq : N < q) (hK : K < q)
    (ha : a ∈ units q) (h : a ∉ p.raw q)
    (hm : (N:ℝ)/C ≤ M) (hm' : (M:ℝ) ≤ C*N) (hk : (N:ℝ)^η ≤ K)
    (hs : (q:ℝ) ≤ (N:ℝ)^(2-δ)) (hc : C ≤ N)
    (hl : C*(N:ℝ)^((2-δ)*p.a) ≤ N) (ht : (2-δ)*p.b ≤ η)
    (hv : ν ≤ p.g) :
    |E q a M N K| ≤ 3*C*(N:ℝ)^(-ν) := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn' := zero_lt_one.trans_le hp
  have hq' := hn.trans hq
  have hc' := zero_lt_one.trans_le hC
  have h₁ : (q:ℝ)^p.a ≤ (N:ℝ)/C := by
    rw [le_div_iff₀ hc',mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc'.le) hl
    rw [Real.rpow_mul hn'.le]
    exact Real.rpow_le_rpow (by positivity) hs (p.hb.le.trans p.ha)
  have h₂ : (q:ℝ)^p.b ≤ (N:ℝ)^η := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hp ht)
    rw [Real.rpow_mul hn'.le]
    exact Real.rpow_le_rpow (by positivity) hs p.hb.le
  have hnq : N ≤ q^3 := hq.le.trans (Nat.le_self_pow (by decide) _)
  have hmq : M ≤ q^3 := by
    have ht : (M:ℝ) ≤ (q:ℝ)^2 := hm'.trans (by
      rw [sq]
      have hh : (N:ℝ) ≤ q := by exact_mod_cast hq.le
      exact mul_le_mul (hc.trans hh) hh hn'.le (by positivity))
    exact (show M ≤ q^2 by exact_mod_cast ht).trans
      (Nat.pow_le_pow_right hq' (by decide))
  have hMk : 0 < M := Nat.cast_pos.mp ((div_pos hn' hc').trans_le hm)
  have hKk : 0 < K := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn' η).trans_le hk)
  have hz := pass_E p ha h hq'
    (band_mem.mpr ⟨hMk,hmq,h₁.trans hm⟩)
    (band_mem.mpr ⟨hn,hnq,h₁.trans (div_le_self hn'.le hC)⟩)
    (band_mem.mpr ⟨hKk,hK.le.trans (Nat.le_self_pow (by decide) _),h₂.trans hk⟩)
  exact hz.trans ((Real.rpow_le_rpow_of_nonpos hn' (by exact_mod_cast hq.le)
    (neg_nonpos.mpr p.hg.le)).trans
    ((Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hv)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))))

end BeyondBox.ApproxPath
