module

public import BeyondBox.MomentGeometry.Interpolation
public import BeyondBox.Contact.Curve

/-!
# The exact dimension charge and the amplified curve inequality
-/

@[expose] public section

noncomputable section

section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Normalization
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

variable {ι F α : Type*} [Fintype ι] [DecidableEq ι]
  {k : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  {Λ : Finset (ι → ℕ)} {K N R : ℕ} {S : Fin R → Site k F α Λ K N}
  {d : Λ → ℕ} {θ v δ : ℝ} {r : ℚ} {μ : ι → ℝ}

def loss (ι : Type*) [Fintype ι] {J : Type*} [Fintype J] (d : J → ℕ) (θ δ : ℝ) :=
  price θ d + Fintype.card ι * δ

def fixed (Λ : Finset (ι → ℕ)) (s : ℕ) := ((Fintype.card ι : ℝ) + Λ.card) * (s : ℝ)

omit [IsAlgClosed k] [DecidableEq ι] in
theorem cuts_bound (S : Site k F α Λ K N) (d : Λ → ℕ) (θ : ℝ) :
    (Fintype.card (Cuts S d θ) : ℝ) ≤ price θ d * S.data.total + Λ.card * (S.s : ℝ) := by
  simp only [Cuts,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  refine (sum_le_sum (s := univ) fun p _ => extras_cost d (S.m p) θ).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fintype.card_coe,Cluster.Data.total,Site.data]
  exact congrArg (price θ d * (∑ p, (S.m p:ℝ)) + ·) (mul_comm (S.s:ℝ) Λ.card)

omit [IsAlgClosed k] [DecidableEq ι] in
theorem added_bound (S : Site k F α Λ K N) (d : Λ → ℕ) (θ : ℝ) (hk : 0 < K)
    (hδ : Cluster.rate K ≤ δ) {s : ℕ} (hs : S.s ≤ s) :
    (Fintype.card (Added S d θ) : ℝ) ≤ loss ι d θ δ * S.data.total + fixed Λ s := by
  rw [Fintype.card_sum,Nat.cast_add,card_tests]
  refine (add_le_add (cuts_bound S d θ) (S.expense_bound hk hδ)).trans ?_
  unfold loss fixed
  have hh : ((Fintype.card ι : ℝ) + Λ.card) * S.s ≤
      (Fintype.card ι + (Λ.card : ℝ)) * s :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by positivity)
  linarith only [hh]

theorem numerical (hr : Rates θ r v) (P : Buffer Λ K N θ r v)
    (T : ScalarMotion S v μ) (hs : ∀ j, Supports (S j) d) (hδ : Cluster.rate K ≤ δ)
    {s n : ℕ} {f : ℝ} (hc : ∀ j, (S j).s ≤ s) (hf : ∀ j, (S j).data.total = f)
    (hn : (n : ℕ∞) ≤ T.D.dimension) :
    (n : ℝ) ≤ T.D.count + R * (loss ι d θ δ * f + fixed Λ s) := by
  have h := ENat.natCast_le_natCast.mp (hn.trans (height hr P T hs))
  have hh : (n:ℝ) ≤ ((T.D.count + ∑ j, Fintype.card (Added (S j) d θ) : ℕ) : ℝ) :=
    by exact_mod_cast h
  rw [Nat.cast_add,Nat.cast_sum] at hh
  refine hh.trans (add_le_add_right ?_ _)
  have hsum := sum_le_sum (s := univ) fun j _ => added_bound (S j) d θ P.length hδ (hc j)
  simpa only [hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hsum

open BeyondBox.Contact

def overhead (Λ : Finset (ι → ℕ)) (R s : ℕ) (n : ι → ℕ) (C : ℝ) :=
  2*C + R * ∑ j, (n j:ℝ) + R * fixed Λ s

theorem comparison (hr : Rates θ r v) (P : Buffer Λ K N θ r v)
    {T : ScalarMotion S v μ} {n : ι → ℕ} {K₀ D₀ B₀ F₀ C : ℝ} {s : ℕ}
    (H : HomData T n K₀ D₀ B₀ F₀ C s) (hs : ∀ j, Supports (S j) d) (hδ : Cluster.rate K ≤ δ) :
    -overhead Λ R s n C ≤
      K₀ + D₀ + 2*B₀ + (1 + R * loss ι d θ δ) * F₀ + BeyondBox.Contact.cost R n μ := by
  have hb := numerical hr P T hs hδ H.support H.total H.localDimension
  unfold overhead
  linarith only [hb,H.tangent,H.equations,mark_cost R n μ]

end BeyondBox.MomentGeometry.Contact

end

/-!
## Amplification on a fixed curve for unequal contact orders
-/

section

open Finset Filter BoxMoments BoxMoments.Clustered
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Finset (ι → ℕ)}
  {d : Λ → ℕ} {θ v δ L : ℝ} {r : ℚ} {μ : ι → ℝ}
  {K N R : ℕ} {n : ι → ℕ}

/-- The comparison has the same marked maps as in the sparse theorem.
We specify the support of each equation, and the new numerical multiplier
of the common contact divisor. -/
structure Fibre {Λ : Finset (ι → ℕ)} (d : Λ → ℕ) (θ v : ℝ) (K N R : ℕ)
    (n : ι → ℕ) (δ L q : ℝ) (ν : ι → ℝ) (C : ℝ) (s : ℕ) where
  k : Type
  F : Type
  α : Type
  [field : Field k]
  [functionField : Field F]
  [algebra : Algebra k F]
  [closed : IsAlgClosed k]
  S : Fin R → Site k F α Λ K N
  supported : ∀ j, Supports (S j) d
  T : ScalarMotion S v ν
  K₀ : ℝ
  D₀ : ℝ
  B₀ : ℝ
  F₀ : ℝ
  main : K₀ + D₀ + 2*B₀ + (1 + R * loss ι d θ δ) * F₀ = q * L
  H : BeyondBox.Contact.HomData T n K₀ D₀ B₀ F₀ C s

theorem Fibre.bound {q : ℝ} {ν : ι → ℝ} {C : ℝ} {s : ℕ}
    (B : Fibre d θ v K N R n δ L q ν C s)
    (hr : Rates θ r v) (P : Buffer Λ K N θ r v) (hδ : Cluster.rate K ≤ δ) :
    -overhead Λ R s n C ≤ q*L + BeyondBox.Contact.cost R n ν := by
  let := B.field
  let := B.functionField
  let := B.algebra
  let := B.closed
  rw [← B.main]
  exact comparison hr P B.H B.supported hδ

/-- The reduction and one-step slope data supplied by the sparse comparison. -/
def Spread {Λ : Finset (ι → ℕ)} (d : Λ → ℕ) (θ v : ℝ) (K N R : ℕ) (n : ι → ℕ)
    (δ L : ℝ) (μ : ι → ℝ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ᶠ ℓ : ℕ in atTop,
    ∃ u : ι → ℕ → ℝ, (∀ j, u j 0 = μ j) ∧ (∀ j, BeyondBox.Contact.Step ℓ (u j) D) ∧
      ∃ (C : ℝ) (s : ℕ), ∃ᶠ t : ℕ in atTop,
        Nonempty (Fibre d θ v K N R n δ L ((ℓ:ℝ)^t) (fun j => u j t) C s)

theorem Spread.curve (H : Spread d θ v K N R n δ L μ)
    (hr : Rates θ r v) (P : Buffer Λ K N θ r v) (hδ : Cluster.rate K ≤ δ) :
    0 ≤ L + BeyondBox.Contact.cost R n μ := by
  by_contra! hn
  let w := (R:ℝ) * ∑ j, (n j:ℝ)
  obtain ⟨ε,he,hε⟩ := exists_pos_mul_lt (neg_pos.mpr hn) w
  let a := -(L + BeyondBox.Contact.cost R n μ + w*ε)
  have ha : 0 < a := by unfold a; linarith only [hε]
  obtain ⟨D,_,hD⟩ := H
  obtain ⟨ℓ,⟨u,hu,hs,C,s,hc⟩,hl,hb⟩ :=
    (hD.and_eventually (BeyondBox.Contact.characteristic (D := D) he)).exists
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hl : 1 < (ℓ:ℝ))
  let E := overhead Λ R s n C
  obtain ⟨t,⟨B⟩,ht'⟩ := (hc.and_eventually (ht.eventually (eventually_gt_atTop (E/a)))).exists
  have hq := (div_lt_iff₀ ha).mp ht'
  have hall (j) : u j t ≤ (ℓ:ℝ)^t * (μ j + ε) := by
    rw [← hu j]
    exact (le_add_of_nonneg_right he.le).trans (BeyondBox.Contact.iteration (hs j) t hb)
  have hg := BeyondBox.Contact.aggregate R n (by positivity) he.le hall
  change BeyondBox.Contact.cost R n _ ≤ (ℓ:ℝ)^t * (BeyondBox.Contact.cost R n μ + w*ε) at hg
  have hB : -E ≤ (ℓ:ℝ)^t * L + BeyondBox.Contact.cost R n (fun j => u j t) := B.bound hr P hδ
  change E < (ℓ:ℝ)^t * a at hq
  unfold a at hq
  linarith only [hg,hB,hq]

end BeyondBox.MomentGeometry.Contact

end
