module

public import BeyondBox.WeightedDiagonal.Concrete
public import BeyondBox.WeightedDiagonal.Scale

/-!
# The two sign classes and the discriminant exponents
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter OAI.NumberTheory.Vojta

variable {a : ℕ}

def Boxes (a : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Region ε → Nonempty (RationalBox a ε)

theorem height_supply (v : TruncatedHeightInequality) (ha : a = 1 ∨ a = 3) (boxes : Boxes a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, ∃ S : Finset ℕ,
      c * H^5 ≤ (S.card : ℝ) ∧ ∀ n ∈ S, 2 ≤ n ∧ (n : ℝ) ≤ 7200 * H^9 ∧
        Squarefree n ∧ n % 4 = a ∧ Realizes n := by
  obtain ⟨ε,hε,hu,hreg⟩ := region_exists
  obtain ⟨D⟩ := boxes ε hε hu hreg
  obtain ⟨c,hc,h⟩ := weighted_values v le_rfl (D.parameterBox hu hreg)
    (fun _ n => Squarefree n ∧ n % 4 = a ∧ Realizes n) (D.good ha hreg)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℝ)] with H hS hH
  obtain ⟨S,hc',hs⟩ := hS
  refine ⟨S,hc',fun n hn => ?_⟩
  obtain ⟨hl,hr⟩ := hs n hn
  have h' : (2 : ℝ) ≤ n := calc
    _ ≤ 7000 * H^9 := by linarith [one_le_pow₀ (n := 9) hH]
    _ ≤ _ := hl
  exact ⟨by exact_mod_cast h',hr⟩

/-- The principal D04 theorem, with both residue classes and the
inertia conclusion included in the realization predicate. -/
theorem icosahedral (v : TruncatedHeightInequality) (ha : a = 1 ∨ a = 3) (boxes : Boxes a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, c * Y^(5/9 : ℝ) ≤
      (((Icc 2 ⌊Y⌋₊).filter fun n => Squarefree n ∧ n % 4 = a ∧ Realizes n).card : ℝ) := by
  let F (Y : ℝ) :=
    (((Icc 2 ⌊Y⌋₊).filter fun n => Squarefree n ∧ n % 4 = a ∧ Realizes n).card : ℝ)
  have h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, c * H^5 ≤ F (7200 * H^9) := by
    obtain ⟨c,hc,h⟩ := height_supply v ha boxes
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with H hH
    obtain ⟨S,hs,hu⟩ := hH
    refine hs.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro n hn
    obtain ⟨hl,hr,hg⟩ := hu n hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,Nat.le_floor hr⟩,hg⟩
  simpa only [Nat.cast_ofNat] using power_scale (m := 5) (n := 9) (A := 7200) (F := F)
    (by norm_num) (by decide) h

/-- Injectivity of positive powers transfers the count to either
discriminant, with all constants valid for all large real cutoffs. -/
theorem distinct_discriminants (v : TruncatedHeightInequality)
    (ha : a = 1 ∨ a = 3) (boxes : Boxes a) {e : ℕ} (he : 0 < e)
    (P : ℕ → Prop) (hp : ∀ n, Realizes n → P (n^e)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X^(5/(9*e) : ℝ) ≤
      (((Icc 1 ⌊X⌋₊).filter P).card : ℝ) := by
  let F (X : ℝ) := (((Icc 1 ⌊X⌋₊).filter P).card : ℝ)
  have h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop,
      c * H^5 ≤ F ((7200 : ℝ)^e * H^(9*e)) := by
    obtain ⟨c,hc,h⟩ := height_supply v ha boxes
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with H hH
    obtain ⟨S,hs,hu⟩ := hH
    refine hs.trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun n => n^e) ?_
      (Nat.pow_left_injective he.ne').injOn))
    intro n hn
    obtain ⟨hl,hr,_,_,hg⟩ := hu n hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by omega),Nat.le_floor ?_⟩,
      hp n hg⟩
    rw [Nat.cast_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hr _
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    power_scale (m := 5) (n := 9*e) (A := (7200 : ℝ)^e) (F := F)
      (by positivity) (by positivity) h

def Regular (d : ℕ) : Prop := ∃ T : RootTower, ∃ n, T.Realizes n ∧ T.regularDisc = d

def Quintic (d : ℕ) : Prop := ∃ T : RootTower, ∃ n, T.Realizes n ∧ T.quinticDisc = d

theorem regular_lower (v : TruncatedHeightInequality) (ha : a = 1 ∨ a = 3) (boxes : Boxes a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X^(1/54 : ℝ) ≤
      (((Icc 1 ⌊X⌋₊).filter Regular).card : ℝ) := by
  rw [show (1/54 : ℝ) = 5/(9*(↑(30 : ℕ) : ℝ)) by norm_num]
  refine distinct_discriminants v ha boxes (e := 30) (by decide) _ ?_
  rintro n ⟨T,hT⟩
  exact ⟨T,n,hT,hT.2.2.2.1⟩

theorem quintic_lower (v : TruncatedHeightInequality) (ha : a = 1 ∨ a = 3) (boxes : Boxes a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X^(5/18 : ℝ) ≤
      (((Icc 1 ⌊X⌋₊).filter Quintic).card : ℝ) := by
  rw [show (5/18 : ℝ) = 5/(9*(↑(2 : ℕ) : ℝ)) by norm_num]
  refine distinct_discriminants v ha boxes (e := 2) (by decide) _ ?_
  rintro n ⟨T,hT⟩
  exact ⟨T,n,hT,hT.2.2.2.2.1⟩

/-- The constructed sieve and weighted comparison leave only the
model, twist and local field-theoretic inputs. -/
theorem Rational.GeometricData.boxes {L : Rational.Level a} (D : Rational.GeometricData L) :
    Boxes a := fun _ hε hu hreg => ⟨Rational.build L D hε hu hreg⟩

theorem icosahedral_of_geometric_data (v : TruncatedHeightInequality)
    (ha : a = 1 ∨ a = 3) {L : Rational.Level a} (D : Rational.GeometricData L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, c * Y^(5/9 : ℝ) ≤
      (((Icc 2 ⌊Y⌋₊).filter fun n => Squarefree n ∧ n % 4 = a ∧ Realizes n).card : ℝ) :=
  icosahedral v ha D.boxes

end BeyondBox.WeightedDiagonal
