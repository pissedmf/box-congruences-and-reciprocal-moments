module

public import BeyondBox.FieldParameters.Local
public import BeyondBox.BranchFactors.Euler
public import BeyondBox.FieldParameters.Passage
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Depth bounds on refining local residue rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter
open scoped Topology

variable {X : Type*} {F : Local X} {p : Nat.Primes} {b : ℝ}

/-- The excess exponent is truncated at n. Both local weights can be
chosen increasing under refinement by using lower approximations on
unresolved branch discs. -/
structure Refinement (F : Local X) where
  parent : Nat.Primes → ℕ → X → X
  maps : ∀ p n y, y ∈ F.rows p (n+1) → parent p n y ∈ F.rows p n
  push : ∀ p n x, x ∈ F.rows p n →
    F.wt p n x = ∑ y ∈ F.rows p (n+1) with parent p n y = x, F.wt p (n+1) y
  increase : ∀ p n y, y ∈ F.rows p (n+1) →
    F.K p n (parent p n y) ≤ F.K p (n+1) y ∧ F.R p n (parent p n y) ≤ F.R p (n+1) y

theorem Refinement.monotone_mean (H : Refinement F) (p : Nat.Primes)
    (f : ℕ → X → ℝ)
    (hf : ∀ n y, y ∈ F.rows p (n+1) → f n (H.parent p n y) ≤ f (n+1) y) :
    Monotone (fun n ↦ F.mean p n (f n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have he (x : X) (hx : x ∈ F.rows p n) : F.wt p n x * f n x =
      ∑ y ∈ F.rows p (n+1), if H.parent p n y = x then F.wt p (n+1) y * f n x else 0 := by
    rw [H.push _ _ _ hx, ← sum_filter, sum_mul]
  rw [Local.mean, sum_congr rfl he, sum_comm, Local.mean]
  refine sum_le_sum fun y hy ↦ ?_
  rw [sum_ite_eq_of_mem _ _ _ (H.maps _ _ _ hy)]
  exact mul_le_mul_of_nonneg_left (hf n y hy) (F.nonneg _ _ _ hy)

def primitiveMass (p : Nat.Primes) := 1 - (p.val : ℝ) ^ (-2:ℝ)

theorem primitiveMass_pos (p : Nat.Primes) : 0 < primitiveMass p := by
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast p.property.one_lt : (1:ℝ) < p.val) (by norm_num))

/-- Only exact-depth upper bounds are needed, including the terminal
capped row. The constant can absorb all finitely many bad primes. -/
structure DepthRows (F : Local X) where
  C : ℝ
  nonneg : 0 ≤ C
  total : ∀ p n, (∑ x ∈ F.rows p n, F.wt p n x) = primitiveMass p
  depth : Nat.Primes → ℕ → X → ℕ
  excess : ∀ p n x, x ∈ F.rows p n → F.K p n x = p.val ^ depth p n x
  cap : ∀ p n x, x ∈ F.rows p n → depth p n x ≤ n
  mass : ∀ p n i, (∑ x ∈ F.rows p n with depth p n x = i + 1, F.wt p n x) ≤
    C * (p.val : ℝ) ^ (-(↑(i + 2) : ℝ))

namespace DepthRows
variable (H : DepthRows F)

include H in
theorem positive_mean (p : Nat.Primes) (n : ℕ) {f : X → ℝ}
    (hf : ∀ x ∈ F.rows p n, 0 < f x) : 0 < F.mean p n f := by
  have hp : 0 < ∑ x ∈ F.rows p n, F.wt p n x := by
    rw [H.total]
    exact primitiveMass_pos _
  have h : ∃ x ∈ F.rows p n, 0 < F.wt p n x := by
    by_contra! h
    exact hp.not_ge (sum_nonpos h)
  obtain ⟨x, hx, hw⟩ := h
  exact sum_pos' (fun i hi ↦ mul_nonneg (F.nonneg _ _ _ hi) (hf _ hi).le)
    ⟨x, hx, mul_pos hw (hf _ hx)⟩

def increment (p : Nat.Primes) (b : ℝ) (i : ℕ) : ℝ :=
  (p.val : ℝ) ^ (b * ↑(i + 1)) - 1

theorem increment_nonneg (p : Nat.Primes) (hb : 0 ≤ b) (i : ℕ) :
    0 ≤ increment p b i := sub_nonneg.mpr
  (Real.one_le_rpow (by exact_mod_cast p.property.pos) (by positivity))

theorem decompose (p : Nat.Primes) (n : ℕ) (b : ℝ) :
    F.moment b p n - primitiveMass p =
    ∑ i ∈ range n, (∑ x ∈ F.rows p n with H.depth p n x = i+1, F.wt p n x)
      * increment p b i := by
  rw [← H.total p n, Local.moment, Local.mean, ← sum_sub_distrib]
  simp_rw [sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [H.excess _ _ _ hx, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  have h := H.cap _ _ _ hx
  cases e : H.depth p n x with
  | zero => simp
  | succ d =>
    have hd : d ∈ range n := mem_range.mpr (by omega)
    simp only [Nat.succ.injEq, Nat.add_one, sum_ite_eq_of_mem _ _ _ hd, increment]
    rw [mul_comm ((d + 1 : ℕ) : ℝ) b]
    ring

theorem moment_bound (p : Nat.Primes) (n : ℕ) (hb : 0 ≤ b) (hb' : b < 1) :
    0 ≤ F.moment b p n - primitiveMass p ∧
    F.moment b p n - primitiveMass p ≤
      H.C * BranchFactors.geomCost b * (p.val : ℝ) ^ (b-2) := by
  rw [H.decompose]
  refine ⟨sum_nonneg fun i _ ↦ mul_nonneg
    (sum_nonneg fun x hx ↦ F.nonneg _ _ _ (mem_filter.mp hx).1) (increment_nonneg p hb i), ?_⟩
  let f := BranchFactors.excess (p.val : ℝ) (fun k ↦ b * ↑(k-1))
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  obtain ⟨hs, hu⟩ := BranchFactors.moment_series hp hb hb'
  have hf : ∀ i, 0 ≤ f i := BranchFactors.excess_nonneg hp (fun _ ↦ by positivity)
  calc
    _ ≤ ∑ i ∈ range n, H.C * f i := by
      refine sum_le_sum fun i _ ↦ ?_
      refine (mul_le_mul_of_nonneg_right (H.mass p n i) (increment_nonneg p hb i)).trans_eq ?_
      simp only [f, BranchFactors.excess, increment, show i + 2 - 1 = i + 1 by omega, mul_assoc]
    _ ≤ H.C * (∑' i, f i) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ ↦ hf i)) H.nonneg
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu H.nonneg).trans_eq (by ring)

end DepthRows

end BeyondBox.FieldParameters

/-! ## Good-prime estimates and positive products without a global moment assumption -/

namespace BeyondBox.FieldParameters

open Filter
open scoped Topology

namespace Local
variable {X : Type*} {F : Local X} {p : Nat.Primes} {b θ : ℝ} {G : Region θ} {B : ℕ}

def limitI (F : Local X) (p : Nat.Primes) : ℝ := ⨆ n, F.integral p n
def limitM (F : Local X) (b : ℝ) (p : Nat.Primes) : ℝ := ⨆ n, F.moment b p n
def eulerI (F : Local X) : ℝ := ∏' p, F.limitI p
def eulerM (F : Local X) (b : ℝ) : ℝ := ∏' p, F.limitM b p

def Ordinary (F : Local X) (θ : ℝ) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ n x, x ∈ F.rows p n →
    1 ≤ F.R p n x ∧ F.R p n x ≤ (F.K p n x : ℝ) ^ θ

theorem moment_upper (D : DepthRows F) (hb : 0 ≤ b) (hb' : b < 1) (p : Nat.Primes) :
    BddAbove (Set.range (F.moment b p)) := by
  refine ⟨primitiveMass p + D.C * BranchFactors.geomCost b * (p.val : ℝ) ^ (b-2), ?_⟩
  rintro _ ⟨n, rfl⟩
  linarith [(D.moment_bound p n hb hb').2]

theorem moment_limit (D : DepthRows F) (H : Refinement F)
    (hb : 0 ≤ b) (hb' : b < 1) (p : Nat.Primes) :
    Tendsto (F.moment b p) atTop (𝓝 (F.limitM b p)) := by
  refine tendsto_atTop_ciSup ?_ (moment_upper D hb hb' p)
  exact H.monotone_mean p (fun n x ↦ (F.K p n x : ℝ) ^ b) fun n y hy ↦
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (H.increase p n y hy).1) hb

theorem moment_size (D : DepthRows F) (hb : 0 ≤ b) (hb' : b < 1) (p : Nat.Primes) :
    0 ≤ F.limitM b p - primitiveMass p ∧ F.limitM b p - primitiveMass p ≤
      D.C * BranchFactors.geomCost b * (p.val : ℝ) ^ (b-2) := by
  have he := le_ciSup (moment_upper D hb hb' p) 0
  refine ⟨(D.moment_bound p 0 hb hb').1.trans (sub_le_sub he le_rfl), ?_⟩
  apply sub_le_iff_le_add.mpr
  exact ciSup_le fun n ↦ sub_le_iff_le_add.mp (D.moment_bound p n hb hb').2

theorem integral_upper (D : DepthRows F) (H : Bounds F B G) (hθ : 0 ≤ θ) (h1 : θ < 1)
    (p : Nat.Primes) : BddAbove (Set.range (F.integral p)) := by
  refine ⟨H.c p * F.limitM θ p, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_ciSup (moment_upper D hθ h1 p) n)
    (zero_le_one.trans (H.one p)))
  rw [moment, integral, mean, mean, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (H.bound _ _ _ hx) (F.nonneg _ _ _ hx)

theorem integral_limit (D : DepthRows F) (R : Refinement F) (H : Bounds F B G)
    (hθ : 0 ≤ θ) (h1 : θ < 1) (p : Nat.Primes) :
    Tendsto (F.integral p) atTop (𝓝 (F.limitI p)) := by
  refine tendsto_atTop_ciSup ?_ (integral_upper D H hθ h1 p)
  exact R.monotone_mean p (F.R p) fun n y hy ↦ (R.increase p n y hy).2

theorem integral_excess (D : DepthRows F) (H : Bounds F B G) (W : F.Ordinary θ)
    (hθ : 0 ≤ θ) (h1 : θ < 1) :
    ∀ᶠ p : Nat.Primes in cofinite, 0 ≤ F.limitI p - primitiveMass p ∧
      F.limitI p - primitiveMass p ≤
        D.C * BranchFactors.geomCost θ * (p.val : ℝ) ^ (θ-2) := by
  filter_upwards [W] with p hp
  constructor
  · refine sub_nonneg.mpr <| le_trans ?_ (le_ciSup (integral_upper D H hθ h1 p) 0)
    rw [← D.total p 0, integral, mean]
    exact sum_le_sum fun x hx ↦ le_mul_of_one_le_right (F.nonneg _ _ _ hx) (hp _ _ hx).1
  · refine le_trans (sub_le_sub ?_ le_rfl) (moment_size D hθ h1 p).2
    refine ciSup_le fun n ↦ le_trans ?_ (le_ciSup (moment_upper D hθ h1 p) n)
    exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hp _ _ hx).2 (F.nonneg _ _ _ hx)

theorem positive_limits (D : DepthRows F) (R : Refinement F) (H : Bounds F B G)
    (W : F.Ordinary θ) (hθ : 0 ≤ θ) (h1 : θ < 1) :
    Nonempty (Limits F θ F.eulerI (F.eulerM (β θ))) ∧
      0 < F.eulerI ∧ 0 < F.eulerM (β θ) := by
  have hi (p : Nat.Primes) : 0 < F.limitI p :=
    (D.positive_mean p 0 (f := F.R p 0) (fun _ hx ↦ (F.pos _ _ _ hx).2)).trans_le
      (le_ciSup (integral_upper D H hθ h1 p) 0)
  have hb := (beta_pos hθ).le
  have hb' := beta_lt h1
  have hm (p : Nat.Primes) : 0 < F.limitM (β θ) p :=
    (primitiveMass_pos p).trans_le (sub_nonneg.mp (moment_size D hb hb' p).1)
  obtain ⟨_, pi, hpi⟩ := BranchFactors.euler_excess hi h1 hθ
    (integral_excess D H W hθ h1) (mul_nonneg D.nonneg (BranchFactors.geomCost_pos h1).le)
  obtain ⟨_, pm, hpm⟩ := BranchFactors.euler_excess hm hb' hb
    (Eventually.of_forall (moment_size D hb hb')) (mul_nonneg D.nonneg (BranchFactors.geomCost_pos hb').le)
  exact ⟨⟨⟨F.limitI, F.limitM (β θ), integral_limit D R H hθ h1, moment_limit D R hb hb',
    pi.hasProd, pm.hasProd⟩⟩, hpi, hpm⟩

end Local

end BeyondBox.FieldParameters
