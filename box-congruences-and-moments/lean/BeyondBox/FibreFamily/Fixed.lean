module

public import BeyondBox.FibreFamily.Scale
public import BeyondBox.FibreFamily.Contact

/-!
# Constant coefficients and fixed Laurent data over the original base
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r x : K} {m b : ℕ} {R : Root D A r m} {p : K[X]}

structure Constant (D : Scale K) (A : Subfield K) (x : K) : Prop where
  ground : x ∈ A
  value : x ≠ 0 → D.Exact x 0
  killed : ∀ B : Derivation ℤ K K, B x = 0

theorem constant_of_perfect {k : Type} [Field k] (φ : k →+* K)
    (hφ : D.Constants φ) (hg : ∀ c, φ c ∈ A)
    {ℓ : ℕ} [CharP K ℓ] (hp : ∀ x : k, ∃ y, y^ℓ = x) (x : k) :
    Constant D A (φ x) := by
  refine ⟨hg x,fun h => hφ.exact (fun he => h (by rw [he,map_zero])),?_⟩
  intro B
  obtain ⟨y,rfl⟩ := hp x
  rw [map_pow,Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]

theorem Constant.high (h : Constant D A x) : D.high x 0 := by
  rcases eq_or_ne x 0 with rfl|hn
  · exact D.zero _
  exact (h.value hn).high

theorem fixed_constant (hx : ∀ B : Derivation ℤ K K, B r = 0 → B x = 0) :
    C x ∈ fixed r := by
  intro B hB
  rw [vary_constant,hx B hB,map_zero]

def fixed_dilation (R : Root D A r m) : fixed r →+* fixed r :=
  ((dilate R.parameter).comp (fixed r).subtype).codRestrict (fixed r) (by
    intro f B h
    ext i
    have hh := congrArg (fun q : K[X] => q.coeff i) (f.property B h)
    rw [coeff_vary,coeff_zero] at hh
    change B ((dilate R.parameter f).coeff i) = _
    rw [dilate_coeff,Derivation.leibniz,hh,Derivation.leibniz_pow,R.parameter_fixed h]
    simp)

theorem fixed_scaled (R : Root D A r m) (b : ℕ) (hp : p ∈ fixed r) :
    R.scaled b p ∈ fixed r := by
  refine (fixed r).mul_mem (fixed_constant ?_) ((fixed_dilation R ⟨_,hp⟩).property)
  intro B hB
  rw [Derivation.leibniz_inv,Derivation.leibniz_pow,R.parameter_fixed hB]
  simp

structure Original (D : Scale K) (A : Subfield K) (p : K[X]) : Prop where
  coeff : ∀ i, Constant D A (p.coeff i)

namespace Original

variable (h : Original D A p) (R : Root D A r m)

include h in
theorem fixed_mem : p ∈ fixed r := by
  intro B _
  ext n
  rw [coeff_vary,(h.coeff n).killed,coeff_zero]

include h in
theorem ground (b i : ℕ) : (R.scaled b p).coeff i ∈ A := by
  rw [R.coeff]
  exact A.mul_mem (A.inv_mem (A.pow_mem R.parameter_ground _))
    (A.mul_mem (h.coeff i).ground (A.pow_mem R.parameter_ground _))

include h in
theorem high (b i : ℕ) : D.high ((R.scaled b p).coeff i) (((i:ℝ)-b)/m) := by
  rw [R.coeff]
  apply D.lower (D.mul (R.parameter_exact.pow b).reciprocal
    (D.mul (h.coeff i).high (R.parameter_exact.pow i).high))
  exact le_of_eq (by ring)

include h in
theorem witness {a : ℕ} (ha : ¬ X^(a+1) ∣ p) (b : ℕ) :
    ∃ i ≤ a, Witness D A (R.scaled b p) m b i := by
  rw [X_pow_dvd_iff] at ha
  push Not at ha
  obtain ⟨i,hi,hn⟩ := ha
  have hne : p.support.Nonempty := ⟨i,mem_support_iff.mpr hn⟩
  let j := p.support.min' hne
  have hj : j ∈ p.support := min'_mem _ _
  have hl : j ≤ i := min'_le _ _ (mem_support_iff.mpr hn)
  refine ⟨j,by omega,R.positive,h.ground R b,?_,h.high R b,?_⟩
  · rw [R.order,X_pow_dvd_iff]
    exact fun k hk => notMem_support_iff.mp fun hv => hk.not_ge (min'_le _ _ hv)
  have he := (h.coeff j).value (mem_support_iff.mp hj)
  rw [R.coeff,show ((j:ℝ)-b)/m = -(b*(1/(m:ℝ)))+(0+j*(1/(m:ℝ))) by ring]
  exact (R.parameter_exact.pow b).inv.mul (he.mul (R.parameter_exact.pow j))

end Original

end BeyondBox.FibreFamily
