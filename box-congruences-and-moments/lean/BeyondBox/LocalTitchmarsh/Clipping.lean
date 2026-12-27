module

public import BeyondBox.LocalTitchmarsh.Law
public import BeyondBox.LocalTitchmarsh.Erasure

/-!
# Removing all exponent caps on any finite collection of atoms
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

abbrev Capped (ι : Type*) (U : Finset ℕ) (C : ℕ) := (U → ι → Fin (C+1)) × (ι → Bool)

variable {ι α β : Type*} {U : Finset ℕ} {C : ℕ}

def clip (C : ℕ) (y : Valuations ι U) : Capped ι U C :=
  (fun p i => ⟨min (y.1 p i) C, Nat.lt_succ_of_le (min_le_right _ _)⟩, y.2)

def liftCap (z : Capped ι U C) : Valuations ι U := (fun p i => (z.1 p i).val, z.2)

def belowCap (C : ℕ) (y : Valuations ι U) := ∀ p i, y.1 p i < C

theorem clip_lift (z : Capped ι U C) : clip C (liftCap z) = z := by
  refine Prod.ext (funext fun p => funext fun i => Fin.ext ?_) rfl
  exact min_eq_left (Nat.le_of_lt_succ (z.1 p i).isLt)

theorem lift_clip_iff {y : Valuations ι U} (hy : belowCap C y) (x : Valuations ι U) :
    liftCap (clip C x) = y ↔ x = y := by
  constructor
  · intro h
    have he := congrArg Prod.snd h
    refine Prod.ext (funext fun p => funext fun i => ?_) he
    have hm := congrArg (fun v => v.1 p i) h
    change min (x.1 p i) C = y.1 p i at hm
    have ht := hy p i
    omega
  · rintro rfl
    exact Prod.ext (funext fun p => funext fun i => min_eq_left (hy p i).le) rfl

theorem lift_iff {y : Valuations ι U} (hy : belowCap C y) (z : Capped ι U C) :
    liftCap z = y ↔ z = clip C y := by
  constructor
  · intro h
    rw [← h, clip_lift]
  · intro h
    rw [h]
    exact (lift_clip_iff hy y).mpr rfl

theorem cap_exists [Fintype ι] (A : Finset (Valuations ι U)) (m : ℕ) :
    ∃ C : ℕ, m < C ∧ ∀ y ∈ A, belowCap C y := by
  let B (y : Valuations ι U) := univ.sup fun p => univ.sup fun i => y.1 p i
  refine ⟨max m (A.sup B) + 1, Nat.lt_succ_of_le (le_max_left _ _), ?_⟩
  intro y hy p i
  refine Nat.lt_succ_of_le (le_trans ?_ (le_max_right _ _))
  refine le_trans ?_ (le_sup (f := B) hy)
  exact le_trans (le_sup (f := y.1 p) (mem_univ i))
    (le_sup (f := fun p => univ.sup (y.1 p)) (mem_univ p))

/-- Permute the two valuation indices and retain the Liouville sign bit. -/
def asValuations (y : (ι → U → ℕ) × (ι → ℤ)) : Valuations ι U :=
  (fun p i => y.1 i p, fun i => decide (y.2 i < 0))

def valuationOf (U : Finset ℕ) (x : ι → ℕ) : Valuations ι U := asValuations (labelAt U x)

/-- Recovery of this unbounded label from the erasure record, with no threshold C. -/
theorem valuation_decoder {l : ℕ} (m : α → ℕ) (a : α → ι → ℕ) (J : ℕ → ι → Set ℝ)
    (hJ : ∀ n i, Set.OrdConnected (J n i)) (K : α → β → ℝ) (profile : β → Erasure ι)
    (h : ∀ t b, K t b ≠ 0 → Fits U l (m t) (J (m t)) (a t) (profile b)) :
    ∃ decode : β → Option (ℕ × Valuations ι U), ∀ t b, K t b ≠ 0 → decode b = observe m
      (fun n t => ∀ i, (a t i : ℝ) ∈ J n i) (fun t => valuationOf U (a t)) t := by
  obtain ⟨d, hd⟩ := readable m a J hJ K profile h
  refine ⟨fun b => (d b).map (fun z => (z.1, asValuations z.2)), ?_⟩
  intro t b ht
  dsimp only
  rw [hd t b ht]
  unfold observe valuationOf
  split <;> rfl

theorem tilt_clip [Fintype ι] {y : Valuations ι U} (hy : belowCap C y)
    (k : Kind) (p : U) :
    tilted k p.val C ((clip C y).1 p) = geometricTilt k p.val (y.1 p) := by
  have he (i : ι) : ((clip C y).1 p i).val = y.1 p i := min_eq_left (hy p i).le
  have hz : (clip C y).1 p = 0 ↔ y.1 p = 0 := by
    constructor
    · intro h
      funext i
      rw [← he, h]
      rfl
    · intro h
      exact funext fun i => Fin.ext ((he i).trans (congrFun h i))
  have hc : column p.val C ((clip C y).1 p) = geometricColumn p.val (y.1 p) := by
    refine prod_congr rfl fun i _ => ?_
    rw [geo, he, ite_eq_right (hy p i).ne]
  simp only [tilted, hc, weight_binary, geometricTilt, hz]

end BeyondBox.LocalTitchmarsh
