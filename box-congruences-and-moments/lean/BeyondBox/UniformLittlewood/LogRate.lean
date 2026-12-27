module

public import BeyondBox.UniformLittlewood.Factor
public import BeyondBox.UniformLittlewood.Supported
public import Mathlib.Data.Nat.Log
public import BeyondBox.PowerProbability.Grid
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# C10. The exact logarithmic exponent for supported denominators
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

section ProductMass

/-- All positive supported denominators up to an integer bound. -/
def products (S : Set ℕ) (N : ℕ) := (Icc 1 N).filter (Supported S)

theorem support_eq {S : Set ℕ} {n : ℕ} (hn : 0 < n) (hs : Supported S n) :
    smoothPart S n = n := by
  unfold smoothPart
  rw [filter_true_of_mem hs, ← Nat.prod_primeFactors_pow_factorization hn.ne']

theorem geom_bound {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    ∑ e ∈ range (i+1), p^e ≤ 2*p^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have hh : 2 * p^i ≤ p^(i+1) := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ hp
    omega

theorem chain_mass {M : Finset ℕ} {v p N : ℕ} (hp : 2 ≤ p)
    (h : ∀ n ∈ M, n ≤ N ∧ n = v*p^(n.factorization p)) :
    ∑ n ∈ M, n ≤ 2*N := by
  by_cases hM : M.Nonempty
  · let e := fun n : ℕ => n.factorization p
    let E := M.image e
    have hE : E.Nonempty := hM.image e
    let k := E.max' hE
    have hk : k ∈ E := max'_mem _ _
    obtain ⟨a,ha,he⟩ := mem_image.mp hk
    have hu : v*p^k ≤ N := by
      rw [← he]
      exact (h a ha).2.symm.trans_le (h a ha).1
    have hi : Set.InjOn e ↑M := by
      intro n hn m hm he'
      exact (h n hn).2.trans ((congrArg (fun t => v*p^t) he').trans (h m hm).2.symm)
    have hs : E ⊆ range (k+1) := fun _ h' =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ h'))
    calc
      _ = ∑ n ∈ M, v*p^(e n) := sum_congr rfl fun n hn => (h n hn).2
      _ = ∑ i ∈ E, v*p^i := by unfold E; rw [sum_image hi]
      _ ≤ ∑ i ∈ range (k+1), v*p^i := sum_le_sum_of_subset hs
      _ = v * (∑ i ∈ range (k+1), p^i) := (mul_sum _ _ _).symm
      _ ≤ v * (2*p^k) := Nat.mul_le_mul_left _ (geom_bound hp k)
      _ = 2*(v*p^k) := by ring
      _ ≤ 2*N := Nat.mul_le_mul_left _ hu
  · simp [not_nonempty_iff_eq_empty.mp hM]

theorem product_mass (s : Finset ℕ) {r : ℕ} (hr : Nat.Prime r) (hr' : r ∉ s)
    {N H : ℕ} (hN : N ≤ 2^H) :
    ∑ n ∈ products (insert r s : Finset ℕ) N, n ≤ (H+1)^s.card * (2*N) := by
  let S : Set ℕ := ↑(insert r s)
  let M := products S N
  obtain ⟨V,hV,hm⟩ := patterns s H
  have hmap : ∀ n ∈ M, smoothPart s n ∈ V := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact hm n h₁ (h₂.trans hN)
  change ∑ n ∈ M, n ≤ _
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum (g := fun _ => 2*N) (fun v _ => chain_mass (v := v) hr.two_le ?_)).trans
      (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hV)
  intro n hn
  obtain ⟨hn,hv⟩ := mem_filter.mp hn
  obtain ⟨hn,hs⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  refine ⟨h₂,?_⟩
  have he : S \ {r} = ↑s := by
    ext p
    by_cases h : p = r <;> simp [S,h,hr']
  have h' := split_prime (n := n) (S := S) (p := r) (by simp [S])
  rw [he,support_eq h₁ hs,hv] at h'
  exact h'

end ProductMass

section Covering

open MeasureTheory Metric Real
open PowerProbability (real_ball_le real_univ)

variable {S : Set ℕ} {Q D : ℝ} {r : ℕ}

theorem uncovered (x : UnitAddCircle) (hQ : 1 ≤ Q) (hd : 0 < D)
    (hm : (↑(∑ n ∈ products S ⌊Q⌋₊, n) : ℝ) ≤ D * (2*Q)) :
    1/(8*D) ≤ supportedWorst S Q x := by
  have hQ' := zero_lt_one.trans_le hQ
  let t := 1/(8*D)
  have ht : 0 < t := by unfold t; positivity
  let T := products S ⌊Q⌋₊
  let U (n : ℕ) := ball (n • x) (t/Q*n)
  have hb : volume.real (⋃ n ∈ T, U n) ≤ 1/2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hh (n : ℕ) (_ : n ∈ T) : volume.real (U n) ≤ 2*(t/Q*(n:ℝ)) :=
      real_ball_le _ (by positivity)
    refine (sum_le_sum hh).trans ?_
    rw [← mul_sum,← mul_sum,← Nat.cast_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ t/Q)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold t
    exact le_of_eq (by field_simp; ring)
  have hn : ∃ γ : UnitAddCircle, γ ∉ ⋃ n ∈ T, U n := by
    by_contra! h
    rw [Set.eq_univ_iff_forall.mpr h,real_univ] at hb
    norm_num at hb
  obtain ⟨γ,hγ⟩ := hn
  refine le_trans ?_ (supportedU_le_sup (γ := γ) hQ)
  apply supportedU_lower hQ
  intro n hn hnQ hs
  have hm' : n ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,Nat.le_floor hnQ⟩,hs⟩
  have hf : t/Q * (n:ℝ) ≤ dist (n • x) γ := by
    rw [dist_comm]
    exact le_of_not_gt fun h => hγ (Set.mem_iUnion₂.mpr ⟨n,hm',mem_ball.mpr h⟩)
  change t ≤ _
  exact le_trans (le_of_eq (by field_simp : t = Q/n * (t/Q*(n:ℝ))))
    (mul_le_mul_of_nonneg_left hf (by positivity))

theorem product_lower (s : Finset ℕ) (hr : r.Prime) (hr' : r ∉ s)
    (x : UnitAddCircle) (hQ : 1 ≤ log Q) (hq : 1 ≤ Q) :
    1 / (8 * (4 * log Q)^s.card) ≤ supportedWorst (insert r s : Finset ℕ) Q x := by
  have hq' := zero_lt_one.trans_le hq
  have hl := zero_lt_one.trans_le hQ
  let H := Nat.log 2 ⌊Q⌋₊
  have hN : 0 < ⌊Q⌋₊ := Nat.le_floor (by simpa using hq)
  have hH : 2^H ≤ ⌊Q⌋₊ := Nat.pow_log_le_self _ hN.ne'
  have hh : ((H+1+1:ℕ):ℝ) ≤ 4*log Q := by
    have h₂ : (2:ℝ)^H ≤ Q := (by exact_mod_cast hH : (2:ℝ)^H ≤ ⌊Q⌋₊).trans
      (Nat.floor_le hq'.le)
    have h := log_le_log (by positivity) h₂
    rw [log_pow] at h
    push_cast
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) H]
  apply uncovered x hq (by positivity)
  have hb : ⌊Q⌋₊ ≤ 2^(H+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  refine (Nat.cast_le.mpr (product_mass s hr hr' hb)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hh _) (mul_le_mul_of_nonneg_left
    (Nat.floor_le hq'.le) (by norm_num)) (by positivity) (by positivity)

end Covering

section LogRate

open Real Filter
open scoped Topology

theorem log_sandwich {F : ℝ → ℝ} {d : ℕ} {C : ℝ} (hC : 0 < C)
    (hl : ∀ᶠ Q : ℝ in atTop, 1 / (8 * (4 * log Q)^d) ≤ F Q)
    (hu : ∀ᶠ Q : ℝ in atTop, F Q ≤ C * (log (log Q) / log Q)^d) :
    Tendsto (fun Q : ℝ => log (F Q) / log (log Q)) atTop (𝓝 (-(d:ℝ))) := by
  let L := fun Q : ℝ => log (log Q)
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  have hℓ : Tendsto (fun Q => log (L Q) / L Q) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    exact hh.comp hL
  let k := -(log 8 + d*log 4)
  have hlo : Tendsto (fun Q => k / L Q - d) atTop (𝓝 (-(d:ℝ))) := by
    simpa using ((tendsto_const_nhds (x := k)).div_atTop hL).sub
      (tendsto_const_nhds (x := (d:ℝ)))
  have hhi : Tendsto (fun Q => log C / L Q + d * (log (L Q)/ L Q) - d) atTop
      (𝓝 (-(d:ℝ))) := by
    simpa using (((tendsto_const_nhds (x := log C)).div_atTop hL).add
      (hℓ.const_mul (d:ℝ))).sub (tendsto_const_nhds (x := (d:ℝ)))
  have ht : ∀ᶠ Q : ℝ in atTop, 0 < log Q ∧ 0 < log (log Q) :=
    (tendsto_log_atTop.eventually (eventually_gt_atTop 0)).and
      (hL.eventually (eventually_gt_atTop 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [ht,hl] with Q hQ h
    obtain ⟨h₁,h₂⟩ := hQ
    refine le_trans ?_ (div_le_div_of_nonneg_right (log_le_log (by positivity) h) h₂.le)
    rw [log_div (by norm_num) (by positivity),log_one,log_mul (by norm_num)
      (by positivity),log_pow,log_mul (by norm_num) h₁.ne']
    unfold L k
    exact le_of_eq (by field_simp; ring)
  · filter_upwards [ht,hl,hu] with Q hQ hl' h
    obtain ⟨h₁,h₂⟩ := hQ
    have hf : 0 < F Q := lt_of_lt_of_le (by positivity) hl'
    refine (div_le_div_of_nonneg_right (log_le_log hf h) h₂.le).trans ?_
    rw [log_mul hC.ne' (by positivity),log_pow,log_div h₂.ne' h₁.ne']
    unfold L
    exact le_of_eq (by field_simp; ring)

/-- Pointwise form, suitable for applying the almost-everywhere upper estimate. -/
theorem supported_exponent (s : Finset ℕ) {r : ℕ} (hr : Nat.Prime r) (hr' : r ∉ s)
    (x : UnitAddCircle) {C : ℝ} (hC : 0 < C)
    (hu : ∀ᶠ Q : ℝ in atTop, supportedWorst (insert r s : Finset ℕ) Q x ≤
      C * (log (log Q) / log Q)^s.card) :
    Tendsto (fun Q : ℝ => log (supportedWorst (insert r s : Finset ℕ) Q x) /
      log (log Q)) atTop (𝓝 (-(s.card:ℝ))) := by
  refine log_sandwich hC ?_ hu
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with Q hq hQ
  exact product_lower s hr hr' x hQ hq

end LogRate

end BeyondBox.UniformLittlewood
