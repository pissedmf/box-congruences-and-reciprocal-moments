module

public import BeyondBox.TwistFrames.Linearity
public import BeyondBox.TwistFrames.Exact
public import BeyondBox.TwistFrames.Concrete
public import BeyondBox.TwistEuler.Main

/-!
# The concrete profile and exact geometric root table
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

variable (hd : 4*A^3+27*B^2 ≠ 0) (F : Dedekind D.r D.bad)

def model (hd : 4*A^3+27*B^2 ≠ 0) (F : Dedekind D.r D.bad) : Profiles (n+1) (P n D.bad) := profiles (D.bounds hd) F

private theorem filter_irrel {ι : Type} (s : Finset ι) (f : ι → Prop) (d e : DecidablePred f) :
    @Finset.filter ι f d s = @Finset.filter ι f e s := by rw [Subsingleton.elim d e]

def labels : Labels A B J (D.model hd F) where
  assign := D.assignment
  valid := fun _ r hr => (D.assignment_spec hr.1 r).1
  weight := by
    intro q
    change b D.r (R A B) q = _ / (m q : ℝ)
    rw [D.b_eq,D.lift_one]
    apply congrArg (fun s : Finset Root => (s.card:ℝ)/(m q:ℝ))
    exact filter_irrel _ _ _ _
  C := D.linear_bound.choose
  linear := D.linear_bound.choose_spec

variable {α η X C E : ℝ}
variable (G₀ : CensusData (D.labels hd F) α η X C E)
  {q : P n D.bad} {k : ℕ} {r : Root}

include G₀ in
theorem window_match (K : ℕ) (hq : q ∈ (D.model hd F).core J (4*α) η X) :
    ((D.row q η ((D.model hd F).dilation X q) K).vectors.filter
      fun v => sq A B v = m q) = G₀.census.window q := by
  ext v
  rw [G₀.window q hq v]
  change v ∈ (D.vectors q η ((D.model hd F).dilation X q)).filter _ ↔
    RealBox A B η ((D.model hd F).dilation X q) v ∧ sq A B v = m q ∧
      D.assignment (m q) (tag A B (m q) v) = q
  rw [mem_filter,D.vector_mem]
  constructor
  · rintro ⟨⟨hb,_,he⟩,hv⟩
    exact ⟨hb,hv,he⟩
  · rintro ⟨hb,hv,he⟩
    have hp : 0 < Q A B v := by
      exact_mod_cast lt_of_le_of_lt (by positivity :
        0 ≤ η^2 * ((D.model hd F).dilation X q)^4) hb.2.1
    exact ⟨⟨hb,hv ▸ sq_dvd hp,he⟩,hv⟩

theorem normalized_mass (hX : 1 < X) (q : P n D.bad) (k : ℕ) (v : ℝ) :
    ((D.model hd F).dilation X q)^2 * v / ((m q*k : ℕ):ℝ)^2 * primFactor (m q*k) =
      Real.sqrt X * v * rootCore z ((D.model hd F).m q) k := by
  rw [Profiles.dilation_sq (D.model hd F) (zero_lt_one.trans hX),
    show (D.model hd F).m q = m q from rfl, Nat.cast_mul, primFactor,rootCore]
  ring

end Colors

end BeyondBox.TwistFrames
