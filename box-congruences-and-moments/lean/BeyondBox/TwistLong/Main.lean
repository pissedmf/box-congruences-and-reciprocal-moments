module

public import BeyondBox.TwistLong.Multiplicity
public import BeyondBox.TwistLong.Box

/-!
# First-minimum and quartic inputs for the extended direction sieve
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistLong

open BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistExtended

variable {A B : ℤ} {X η M : ℝ} {hd : 4*A^3+27*B^2 ≠ 0}

private theorem select_shortest {S : Finset (Item hd)} (R : Regular hd X S) (x : Item hd) :
    ∃ (v : Vec) (i : ℕ), x ∈ S → Shortest hd x v i := by
  by_cases hx : x ∈ S
  · obtain ⟨w, hw, hn, he⟩ := lam_exists (R.root x hx)
    obtain ⟨i, v, hi, hp, rfl⟩ := split_vector hn
    have hq := R.nonzero x hx _ hn hw he.le
    rw [q_scale] at hq
    exact ⟨v, i, fun _ => ⟨hi, hp, fun h => hq (by rw [h, mul_zero]), hw, he⟩⟩
  · exact ⟨0, 0, fun h => False.elim (hx h)⟩

private theorem allowance_cube (hx : 0 ≤ X) (Z : Allowance A B η (X^2) M) :
    M^3 ≤ X^(lossExp η) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, show 3*2 = 6 by decide]
  have h := Z.cost
  rw [pow_two X, Real.mul_rpow hx hx, ← pow_two] at h
  exact h

private theorem filter_irrel {ι : Type} (s : Finset ι) (f : ι → Prop) (d e : DecidablePred f) :
    @Finset.filter ι f d s = @Finset.filter ι f e s := by rw [Subsingleton.elim d e]

/-- The actual first minima satisfy the multiplicity and content
requirements uniformly over regular families. No counting statement
about short vectors is assumed. -/
theorem minima (hd : 4*A^3+27*B^2 ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ S, Regular hd X S →
      Nonempty (Minima S H (weight A B) (TwistExtended.lam hd) X (X^(lossExp η))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (coeff A B),
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).eventually (eventual_allowance hd hη)]
    with X hx hc hM
  obtain ⟨M, Z⟩ := hM
  intro S R
  choose t e ht using select_shortest R
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  have hcost := allowance_cube hx0 Z
  have h1 : 1 ≤ X^(lossExp η) := (one_le_pow₀ Z.one).trans hcost
  refine ⟨⟨t, e, fun x => (u hd x : ℝ), fun x h => (ht x h).pos, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x h
    have D := ht x h
    exact ⟨height_one (by
      intro he
      apply D.nz
      rw [he, Q]
      simp), one_le_weight D.prim D.nz⟩
  · intro x h
    rw [← height_scale]
    exact (ht x h).height.le
  · intro x h
    refine (lam_upper (R.root x h)).trans ((R.small x h).trans ?_)
    exact le_of_sq_le_sq ((Real.sq_sqrt hx0).trans_le (le_self_pow₀ hx (by decide : 2 ≠ 0))) hx0
  · intro x h
    exact (lam_upper (R.root x h)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)
  · intro x h
    have D := ht x h
    exact square_bound D.pos D.prim D.nz (R.root x h) D.span
  · intro v i
    refine le_trans ?_ ((multiplicity hx hc Z R ht v i).trans hcost)
    exact le_of_eq (congrArg (fun T : Finset (Item hd) => (T.card : ℝ))
      (filter_irrel S (fun x => t x = v ∧ e x = i) _ _))

end BeyondBox.TwistLong
