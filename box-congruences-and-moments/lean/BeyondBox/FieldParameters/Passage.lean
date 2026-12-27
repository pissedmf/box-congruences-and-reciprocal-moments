module

public import BeyondBox.FieldParameters.Local
public import BeyondBox.FieldParameters.Primitive

/-!
# Summing the discrepancy over varying residue classes and moduli
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

variable {τ : Type*}

namespace Classes
variable (U : Classes τ)

/-- A decomposition by accepted classes. Representatives having content
one are counted on both sides, with the origin excluded. -/
structure Lattice (s : Finset τ) (g : τ → ℕ) (T D : ℝ) (f : τ → ℝ) : Prop where
  content : ∀ i ∈ U.J, ∀ x ∈ U.vectors i, 0 < g x ∧ (g x : ℝ) ≤ P T ∧ (g x).Coprime U.q
  area_bound : ∀ i ∈ U.J, 0 ≤ U.area i ∧ U.area i ≤ 4 * P T ^ 2
  davenport : ∀ i ∈ U.J, Davenport (U.vectors i) g U.q (P T) (U.area i) D
  included : ∀ i ∈ U.J, ∀ x ∈ U.vectors i, g x = 1 → x ∈ s
  partition : ∀ x ∈ s, f x =
    ∑ i ∈ U.J, if x ∈ U.vectors i ∧ g x = 1 then (1:ℝ) else 0

theorem lattice_count {s : Finset τ} {g : τ → ℕ} {T D : ℝ} {f : τ → ℝ}
    (H : U.Lattice s g T D f) :
    (∑ x ∈ s, f x) = ∑ i ∈ U.J, primitive (U.vectors i) g := by
  rw [sum_congr rfl H.partition, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have he : s.filter (fun x ↦ x ∈ U.vectors i ∧ g x = 1) =
      (U.vectors i).filter (fun x ↦ g x = 1) := by
    ext x
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h ↦ H.included i hi x h.1 h.2
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, primitive]

theorem lattice_discrepancy {s : Finset τ} {g : τ → ℕ} {T D : ℝ} {f : τ → ℝ}
    (hT : 1 ≤ T) (hd : 0 ≤ D) (H : U.Lattice s g T D f) :
    |(∑ x ∈ s, f x) - U.volume * density U.q| ≤
      (U.q : ℝ) ^ 2 * ((2 * D + 8) * P T * (1 + Real.log (P T))) := by
  rw [U.lattice_count H, volume, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s := U.J) (fun i hi ↦ primitive_discrepancy (height_one hT)
    U.pos hd (H.area_bound i hi).1 (H.area_bound i hi).2
    (H.content i hi) (H.davenport i hi))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hp := height_one hT
  have hl := Real.log_nonneg hp
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast U.card) (by positivity)

end Classes

def localArea (U : ℕ → ℕ → Classes τ) (k d : ℕ) : ℝ :=
  (U k d).volume * density (U k d).q

theorem signed_uniform {l : ℕ} {f g : ℕ → ℕ → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (h : ∀ k ∈ cuts l, ∀ d ∈ cuts l, μ d ≠ 0 → |f k d - g k d| ≤ M) :
    |signed l f - signed l g| ≤ (l : ℝ) ^ 2 * M := by
  rw [signed, signed, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ cuts l, ∑ _d ∈ cuts l, M := by
      refine sum_le_sum fun k hk ↦ ?_
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun d hd ↦ ?_
      rw [← mul_sub, abs_mul]
      by_cases he : μ d = 0
      · simpa [he] using hm
      · exact (mul_le_of_le_one_left (abs_nonneg _) (mobius_abs _)).trans (h k hk d hd he)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, cuts, Nat.card_Icc, Nat.add_sub_cancel]
      ring

theorem lattice_total {θ D T : ℝ} {B : ℕ} {s : Finset τ} {g : τ → ℕ}
    {f : τ → ℕ → ℕ → ℝ} {U : ℕ → ℕ → Classes τ}
    (hθ : 0 ≤ θ) (hT : 1 ≤ T) (hd : 0 ≤ D)
    (h : ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
      (U k d).q ≤ B * k ^ 3 * d ^ 2 ∧
      (U k d).Lattice s g T D (fun x ↦ f x k d)) :
    |(∑ x ∈ s, signed (L T) (f x)) - signed (L T) (localArea U)| ≤
      2 * (B : ℝ) ^ 2 * (2 * D + 8) * error θ T := by
  have hp := height_one hT
  have hl := Real.log_nonneg hp
  have he := signed_linear (L T) s (fun _ ↦ 1) f
  simp only [one_mul] at he
  rw [he]
  let W := (2 * D + 8) * P T * (1 + Real.log (P T))
  have hw : 0 ≤ W := by unfold W; positivity
  refine (signed_uniform (M := ((B : ℝ) * (L T : ℝ)^3 * (L T : ℝ)^2)^2 * W)
    (by positivity) ?_).trans ?_
  · intro k hk d hd' hn
    obtain ⟨hq, hlat⟩ := h k hk d hd' hn
    refine ((U k d).lattice_discrepancy hT hd hlat).trans ?_
    have hk' := (mem_Icc.mp hk).2
    have hd'' := (mem_Icc.mp hd').2
    apply mul_le_mul_of_nonneg_right _ hw
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
    exact_mod_cast hq.trans (by gcongr)
  · have hx := mul_le_mul_of_nonneg_left (summed_lattice_gain hθ hT)
      (by positivity : 0 ≤ (B : ℝ) ^ 2 * (2 * D + 8))
    unfold W
    linarith only [hx]

end BeyondBox.FieldParameters

/-! ## Restoring the Euler product through finite independent approximations -/

namespace BeyondBox.FieldParameters

open Filter ArithmeticFunction
open scoped Moebius Topology

variable {X τ : Type*} {B : ℕ} {T D θ : ℝ} {G : Region θ} {F : Local X}
    {U : ℕ → ℕ → Classes τ}

def truncatedArea (U : ℕ → ℕ → Classes τ) (S : Finset Nat.Primes) (k d : ℕ) : ℝ :=
  (U k d).volume * ∏ p ∈ S, factor (U k d).q p

def areaTest (F : Local X) (S : Finset Nat.Primes) (n : ℕ) (B : ℕ)
    (G : Region θ) (T : ℝ) (x : S → X) : ℕ → ℕ → ℝ :=
  test B (F.excess S n x) (fun k ↦ G.area T (F.partialR S n B x k))

def ClassReadings (F : Local X) (S : Finset Nat.Primes) (n : ℕ) (B : ℕ)
    (G : Region θ) (T : ℝ) (U : ℕ → ℕ → Classes τ) : Prop :=
  ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
    Nonempty ((U k d).Cylinder F S n (fun x ↦ areaTest F S n B G T x k d))

def CoversModuli (S : Finset Nat.Primes) (l : ℕ) (U : ℕ → ℕ → Classes τ) : Prop :=
  ∀ k ∈ cuts l, ∀ d ∈ cuts l,
    (∏ p ∈ S, p.val ^ (U k d).q.factorization p.val) = (U k d).q

theorem covers_eventually (l : ℕ) (U : ℕ → ℕ → Classes τ) :
    ∀ᶠ S : Finset Nat.Primes in atTop, CoversModuli S l U := by
  unfold CoversModuli
  refine (eventually_all_finset _).mpr fun k _ ↦ (eventually_all_finset _).mpr fun d _ ↦ ?_
  exact Classes.eventually_modulus (U k d).pos

theorem signed_cylinder {S : Finset Nat.Primes} {n : ℕ}
    (hc : CoversModuli S (L T) U) (hr : ClassReadings F S n B G T U) :
    (∑ x ∈ F.sample S n, F.weight S n x * signed (L T) (areaTest F S n B G T x)) =
      signed (L T) (truncatedArea U S) := by
  rw [signed_linear]
  unfold signed
  refine sum_congr rfl fun k hk ↦ sum_congr rfl fun d hd ↦ ?_
  by_cases he : μ d = 0
  · simp [he]
  · obtain ⟨H⟩ := hr k hk d hd he
    exact congrArg ((μ d : ℝ) * ·) ((U k d).area_identity H (hc k hk d hd))

theorem finite_comparison (H : Local.Bounds F B G) (h0 : 0 ≤ θ) (hθ : θ < 1)
    (hT : 1 ≤ T) (hd : 0 ≤ D) (ht : ∀ K : ℕ, 0 < K →
      (K.divisors.card : ℝ) ^ 2 ≤ D * (K : ℝ) ^ γ θ)
    {S : Finset Nat.Primes} {n : ℕ} (hc : CoversModuli S (L T) U)
    (hr : ClassReadings F S n B G T U) :
    |signed (L T) (truncatedArea U S) - T ^ 2 * G.V * ∏ p ∈ S, F.integral p n| ≤
    comparisonCost G D * error θ T * ∏ p ∈ S, F.moment (β θ) p n := by
  have hmain : (∑ x ∈ F.sample S n, F.weight S n x * (T ^ 2 * G.V * F.correction S n x)) =
      T ^ 2 * G.V * ∏ p ∈ S, F.integral p n := by
    rw [← F.integral_product, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [← signed_cylinder hc hr, ← hmain, ← F.moment_product]
  refine abs_weighted_sum (fun _ hx ↦ F.weight_nonneg S n hx) fun x hx ↦ ?_
  have hk := F.excess_pos S n hx
  rw [← Local.partial_eq H hx, mul_assoc (comparisonCost G D)]
  exact signed_area_error G B hθ hT hk hd (ht _ hk)
    (fun k _ ↦ Local.partial_bound H h0 hx k)

theorem signed_limit (l : ℕ) (U : ℕ → ℕ → Classes τ) :
    Tendsto (fun S : Finset Nat.Primes ↦ signed l (truncatedArea U S)) atTop
      (𝓝 (signed l (localArea U))) := by
  unfold signed truncatedArea localArea
  refine tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun d _ ↦ ?_
  have hp : Tendsto (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, factor (U k d).q p)
      atTop (𝓝 (density (U k d).q)) := density_product _
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hp)

/-- The local limits are taken at each fixed prime. The two products
are the correction integral and one admissible excess moment. -/
structure Limits (F : Local X) (θ I M : ℝ) where
  i : Nat.Primes → ℝ
  m : Nat.Primes → ℝ
  integral : ∀ p, Tendsto (F.integral p) atTop (𝓝 (i p))
  moment : ∀ p, Tendsto (F.moment (β θ) p) atTop (𝓝 (m p))
  product : HasProd i I
  product_moment : HasProd m M

theorem pass_to_product {I M : ℝ} (H : Local.Bounds F B G) (J : Limits F θ I M)
    (h0 : 0 ≤ θ) (hθ : θ < 1) (hT : 1 ≤ T) (hd : 0 ≤ D)
    (ht : ∀ K : ℕ, 0 < K → (K.divisors.card : ℝ) ^ 2 ≤ D * (K : ℝ) ^ γ θ)
    (hr : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ᶠ n : ℕ in atTop, ClassReadings F S n B G T U) :
    |signed (L T) (localArea U) - T ^ 2 * G.V * I| ≤ comparisonCost G D * error θ T * M := by
  have hi : Tendsto (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, J.i p) atTop (𝓝 I) := J.product
  have hm : Tendsto (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, J.m p) atTop (𝓝 M) := J.product_moment
  refine le_of_tendsto_of_tendsto ((signed_limit (L T) U).sub
    (hi.const_mul (T ^ 2 * G.V))).abs (hm.const_mul (comparisonCost G D * error θ T)) ?_
  filter_upwards [covers_eventually (L T) U, hr] with S hs hS
  have hii := tendsto_finsetProd S (fun p _ ↦ J.integral p)
  have hmm := tendsto_finsetProd S (fun p _ ↦ J.moment p)
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := signed (L T) (truncatedArea U S))).sub
    (hii.const_mul (T ^ 2 * G.V))).abs (hmm.const_mul (comparisonCost G D * error θ T)) ?_
  filter_upwards [hS] with n hn
  exact finite_comparison H h0 hθ hT hd ht hs hn

end BeyondBox.FieldParameters
