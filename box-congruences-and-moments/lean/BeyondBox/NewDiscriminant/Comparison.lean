module

public import BeyondBox.NewDiscriminant.Inertia
public import BeyondBox.NewDiscriminant.Contact
public import BoxMoments.Birational.Divisors
public import BoxMoments.Geometry.Fixed

/-!
# The discriminant estimate from the rational truncated inequality
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.NewDiscriminant

section

open Finset Filter BoxMoments BoxMoments.Geometry

open Contact

/-- The original boundary data. Both the linear coefficient and the height
representative are fixed before a separation schedule is chosen. -/
structure Boundary (Ω : Type) (l : Filter Ω) (h : Ω → ℝ) where
  labels : Finset ℕ
  orders : Ω → ℕ → Orders
  metric : Birational.Section Ω
  C₀ : ℝ
  positive : 0 < C₀
  B₀ : ℝ
  compare : ∀ᶠ x in l, 0 ≤ h x ∧ metric.effective.height x ≤ C₀ * h x + B₀

variable {Ω G : Type} [Group G] {s : ℕ} {l : Filter Ω} {h : Ω → ℝ}

/-- Geometry on an arbitrary finite sequence of boundary blowups. Neither
the separation conclusion nor a global discriminant estimate is assumed.
The local root chart is required only where one geometric component is met. -/
structure Model (pairs : FixedPair → Prop) (ind : G → ℕ) (d : Ω → Fin s → ℕ)
    (O : Boundary Ω l h) (T : Finset ℕ) (f : Orders → Orders) where
  U : Type
  base : U → Ω
  Y : FixedPair
  allowed : pairs Y
  lift : U → Y.datum.Point
  generic : ∀ P : Y.datum.Point → Prop, (∀ᶠ y in Y.datum.generic, P y) →
    ∀ᶠ x in l, ∃ z : U, base z = x ∧ P (lift z)
  A : ℝ
  positive : 0 < A
  B : ℝ
  ample : ∀ z, Y.hA (lift z) ≤ A * h (base z) + B
  correction : Birational.Section U
  bad : Finset ℕ
  old : ∀ z, ∀ p ∈ Y.contacts (lift z), p ∉ bad →
    -Real.log (O.metric.norm p (base z)) =
      (Contact.mass O.labels (O.orders (base z) p) : ℝ) * Real.log p
  tame : ∀ z, ∀ p ∈ Y.contacts (lift z), p ∉ bad →
    ¬ crossing T (f (O.orders (base z) p)) →
      ∃ i ∈ T, ∃ σ : Fin s → G,
        0 < f (O.orders (base z) p) i ∧
        -Real.log (correction.norm p z) =
          (f (O.orders (base z) p) i : ℝ) / orderOf σ * Real.log p ∧
        Nonempty (RootChart ind σ (f (O.orders (base z) p) i)
          (fun j => (d (base z) j).factorization p))

/-- Discriminants at the chosen tuple, including the common-field option. -/
def Eligible (i : Option (Fin s)) (d : Fin s → ℕ) : Prop :=
  (∀ j, 0 < d j) ∧ (∀ t, i = some t → ∀ j, d j = d t)

namespace Model

variable [Fintype G] {pairs : FixedPair → Prop} {ind : G → ℕ} {d : Ω → Fin s → ℕ}
  {O : Boundary Ω l h} {T : Finset ℕ} {f : Orders → Orders}
  (R : Model pairs ind d O T f) {b : ℝ} {M : ℕ}

def good (z : R.U) :=
  R.Y.contacts (R.lift z) \ (R.bad ∪ R.correction.effective.bad)

/-- A shallow contact uses the tame sheet action. A deep contact is paid for
by its multiplicity on the original boundary. -/
theorem local_bound (hb : IndexBound ind b) (hM : 0 < M)
    (hs : ∀ a, Contact.mass O.labels a ≤ M → ¬ crossing T (f a))
    (i : Option (Fin s)) (z : R.U) (hz : Eligible i (d (R.base z))) (p : ℕ)
    (hp : p ∈ R.good z) :
    Real.log p ≤ -Real.log (R.correction.norm p z) +
      charge i b (fun j => (d (R.base z) j).factorization p) * Real.log p +
      (1 / (M : ℝ)) * -Real.log (O.metric.norm p (R.base z)) := by
  obtain ⟨hc,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hg,he⟩ := not_or.mp (mt mem_union.mpr hout)
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (R.Y.prime _ p hc).one_le)
  rw [R.old z p hc hg]
  by_cases hm : Contact.mass O.labels (O.orders (R.base z) p) ≤ M
  · obtain ⟨a,_,σ,hu,hcorr,⟨C⟩⟩ := R.tame z p hc hg (hs _ hm)
    have hh := hb.local_charge σ hu i C.power (by
      intro t ht j
      rw [hz.2 t ht j])
    rw [hcorr,← add_mul]
    exact (le_mul_of_one_le_left hl hh).trans (le_add_of_nonneg_right (by positivity))
  · have hr : 1 ≤ (1 / (M : ℝ)) * Contact.mass O.labels (O.orders (R.base z) p) := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < (M : ℝ)),one_mul]
      exact_mod_cast (lt_of_not_ge hm).le
    have ht : 0 ≤ -Real.log (R.correction.norm p z) :=
      neg_nonneg.mpr (Real.log_nonpos ((R.correction.effective.positive z).2 p).le
        (R.correction.effective.upper p he z))
    rw [← mul_assoc (1 / (M : ℝ))]
    exact (le_mul_of_one_le_left hl hr).trans (le_add_of_nonneg_left
      (add_nonneg ht (mul_nonneg (charge_nonneg i hb.nonneg fun _ => Nat.cast_nonneg _) hl)))

end Model

end

section

open Finset Filter BoxMoments BoxMoments.Geometry

open Contact

variable {Ω G : Type} [Group G] [Fintype G] {s : ℕ} {l : Filter Ω} {h : Ω → ℝ}
  {pairs : FixedPair → Prop} {ind : G → ℕ} {d : Ω → Fin s → ℕ}
  {O : Boundary Ω l h} {T : Finset ℕ} {f : Orders → Orders}
  (R : Model pairs ind d O T f) {b ρ : ℝ} {M : ℕ}

namespace Model

omit [Fintype G] in
theorem count_good (z : R.U) :
    R.Y.count (R.lift z) ≤ (∑ p ∈ R.good z, Real.log p) +
      ∑ p ∈ R.bad ∪ R.correction.effective.bad, Real.log p := by
  let B := R.bad ∪ R.correction.effective.bad
  let S := R.Y.contacts (R.lift z)
  have hpart : (∑ p ∈ S \ B, Real.log p) + ∑ p ∈ S ∩ B, Real.log p =
      ∑ p ∈ S, Real.log p := by
    rw [add_comm,sum_inter_add_sum_sdiff]
  unfold FixedPair.count
  rw [← hpart]
  apply add_le_add le_rfl
  refine sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => ?_
  cases p with
  | zero => simp
  | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

/-- The count comparison including its bounded contribution from omitted primes. -/
theorem count_bound (hb : IndexBound ind b) (hM : 0 < M)
    (hs : ∀ a, Contact.mass O.labels a ≤ M → ¬ crossing T (f a)) (i : Option (Fin s)) :
    ∃ C : ℝ, ∀ z : R.U, Eligible i (d (R.base z)) →
      R.Y.count (R.lift z) ≤ R.correction.effective.height z +
        charge i b (fun j => Real.log (d (R.base z) j)) +
        (1 / (M : ℝ)) * O.metric.effective.height (R.base z) + C := by
  obtain ⟨E,_,he⟩ := R.correction.effective.partial_height
  obtain ⟨D,_,hd⟩ := O.metric.effective.partial_height
  refine ⟨E + (1 / (M : ℝ)) * D +
    ∑ p ∈ R.bad ∪ R.correction.effective.bad, Real.log p,fun z hz => ?_⟩
  have H := sum_le_sum (R.local_bound hb hM hs i z hz)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at H
  have h₁ := mul_le_mul_of_nonneg_left (hd (R.base z) (R.good z))
    (by positivity : 0 ≤ 1 / (M : ℝ))
  have h₂ := sum_charge i hb.nonneg hz.1 (R.good z)
  linarith only [R.count_good z,H,he z (R.good z),h₁,h₂]

/-- A representative for the height of K + Δ. -/
def canonical (z : R.U) :=
  R.Y.hKD (R.lift z) - R.correction.effective.height z

/-- The ample coefficient is chosen after the blowups. The Vojta inequality
is needed only at rational points. -/
theorem compare (V : Truncated (FixedPair.dataOf pairs))
    (hb : IndexBound ind b) (hρ : 0 < ρ) (hM : 0 < M)
    (hsmall : (1 / (M : ℝ)) * O.C₀ ≤ ρ / 2)
    (hs : ∀ a, Contact.mass O.labels a ≤ M → ¬ crossing T (f a)) (i : Option (Fin s)) :
    ∃ C : ℝ, ∀ᶠ x in l, ∃ z : R.U, R.base z = x ∧
      (Eligible i (d x) → R.canonical z ≤
        charge i b (fun j => Real.log (d x j)) + ρ * h x + C) := by
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (div_pos (half_pos hρ) R.positive)
  have heta : 0 < η := by exact_mod_cast hη
  have hcost := ((lt_div_iff₀ R.positive).mp hη').le
  obtain ⟨A,hA⟩ := V R.Y.datum ⟨R.Y,R.allowed,rfl⟩ η heta
  obtain ⟨B,hB⟩ := R.count_bound hb hM hs i
  refine ⟨A+B+(η:ℝ)*R.B+(1/(M:ℝ))*O.B₀,?_⟩
  filter_upwards [R.generic _ hA,O.compare] with x hx ho
  obtain ⟨z,rfl,hz⟩ := hx
  refine ⟨z,rfl,fun h => ?_⟩
  change R.Y.hKD (R.lift z) ≤ R.Y.count (R.lift z) + (η:ℝ)*R.Y.hA (R.lift z) + A at hz
  unfold canonical
  have ha := mul_le_mul_of_nonneg_left (R.ample z) hη.le
  have hc := mul_le_mul_of_nonneg_left ho.2 (by positivity : 0 ≤ 1/(M:ℝ))
  have hsl := mul_le_mul_of_nonneg_right (add_le_add hsmall hcost) ho.1
  linarith only [hz,hB z h,ha,hc,hsl]

end Model

theorem Boundary.prepare (O : Boundary Ω l h) (hρ : 0 < ρ) :
    ∃ (M : ℕ) (T : Finset ℕ) (f : Orders → Orders),
      0 < M ∧ (1 / (M : ℝ)) * O.C₀ ≤ ρ / 2 ∧ Route O.labels T f ∧
      ∀ a, Contact.mass O.labels a ≤ M → ¬ crossing T (f a) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (O.C₀ / (ρ / 2))
  have hpos := (div_pos O.positive (half_pos hρ)).trans hM
  obtain ⟨T,f,hr,hs⟩ := separate O.labels M
  refine ⟨M,T,f,by exact_mod_cast hpos,?_,hr,hs⟩
  rw [one_div,inv_mul_eq_div,div_le_iff₀ hpos,mul_comm]
  exact ((div_lt_iff₀ (half_pos hρ)).mp hM).le

end

end BeyondBox.NewDiscriminant
