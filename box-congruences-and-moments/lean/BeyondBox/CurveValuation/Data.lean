module

public import BeyondBox.CurveValuation.Finite
public import BeyondBox.CurveValuation.Count
public import BeyondBox.CurveValuation.Source

/-!
# A common countable field for the equation, the Taylor pair and its normalization
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Jet BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance moduleIntData : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Geometric

variable (H : FibreFamily.Sequence U d N γ)

theorem coordinates (j : Fin 2) :
    H.source.direction.XY j = U.take (H.source.coordinate j) := by
  fin_cases j <;> rfl

theorem jet_mem (j : Fin 2) (n : ℕ) :
    jet H.source.direction.main n (U.take (H.source.coordinate j)) ∈ (tape H).field := by
  let := U.char_zero H.grows
  obtain ⟨y,hy,he⟩ := H.jet_approx j n one_pos
  have hg : U.take y ∈ (tape H).field := by
    apply Tape.belongs (poles H) (c := γ j + 1)
    filter_upwards [he] with i hi
    obtain ⟨p,hp,hd,_⟩ := hi
    exact ⟨p,hp,hd⟩
  rw [hy] at hg
  have hn : (n.factorial:U.Limit) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  simpa only [div_mul_cancel₀ _ hn] using
    (tape H).field.mul_mem hg (natCast_mem (tape H).field n.factorial)

variable (Q : ∀ i, Control (H.site i))

def data : Subfield U.Limit :=
  Subfield.closure (H.source.direction.gens ∪
    Set.range (fun e : Exponent => U.take (H.scalar Q e)))

theorem small : H.source.direction.coeffs ≤ data H Q :=
  Subfield.closure_mono Set.subset_union_left

theorem scalar_mem (e : Exponent) : U.take (H.scalar Q e) ∈ data H Q :=
  Subfield.subset_closure (Or.inr ⟨e,rfl⟩)

theorem point_mem (j : Fin 2) : U.take (H.source.coordinate j) ∈ data H Q := by
  apply small H Q
  apply H.source.direction.generator
  fin_cases j
  · exact ⟨0,Or.inl rfl⟩
  exact ⟨0,Or.inr rfl⟩

theorem countable : Countable (data H Q) := by
  have h : H.source.direction.gens.Countable := by
    let G := H.source.direction
    apply ((Set.countable_range (fun n => jet G.main n G.X)).union
      (Set.countable_range (fun n => jet G.main n G.Y))).mono
    rintro x ⟨n,he|he⟩
    · exact Or.inl ⟨n,he.symm⟩
    exact Or.inr ⟨n,he.symm⟩
  have : Countable Exponent := by
    obtain ⟨f,hf⟩ := exists_injective_nat (ℕ × ℕ)
    refine ⟨⟨fun e => f (e 0,e 1),?_⟩⟩
    intro a b h
    have he := hf h
    ext j
    fin_cases j
    · exact congrArg Prod.fst he
    exact congrArg Prod.snd he
  exact closure_countable (h.union (Set.countable_range _))

theorem within : data H Q ≤ (tape H).field := by
  apply Subfield.closure_le.mpr
  rintro x (⟨n,hx|hx⟩|⟨e,rfl⟩)
  · rw [hx]
    exact jet_mem H 0 n
  · rw [hx]
    exact jet_mem H 1 n
  exact (tape H).take_sample (scalar_sample H Q e)

abbrev path := restricted H.source.direction (data H Q) (small H Q)

theorem path_coeff (j : Fin 2) (n : ℕ) :
    ((PowerSeries.coeff n (path H Q j) : data H Q) : U.Limit) =
      jet H.source.direction.main n (U.take (H.source.coordinate j)) /
      (n.factorial:U.Limit) := by
  rw [path,restricted,PowerSeries.coeff_mk]
  change PowerSeries.coeff n (motion H.source.direction j) = _
  rw [motion,expCoeff,coordinates]

end Geometric

end BeyondBox.CurveValuation
