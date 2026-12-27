module

public import BeyondBox.CurveValuation.Orders
public import BoxMoments.Witness.Closed
public import BoxMoments.Scaling.Residue
public import Mathlib.RingTheory.Valuation.Algebraic

@[expose] public section

noncomputable section

section

/-!
# Extending a real valuation to an algebraic field extension
-/

open BoxMoments BoxMoments.Scaling IsLocalRing
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

namespace Value

def Compatible (D : Value F) (W : Valuation E Γ) :=
    ∀ a b : F, a ≠ 0 → b ≠ 0 →
      (W (algebraMap F E a) ≤ W (algebraMap F E b) ↔ D.v b ≤ D.v a)

theorem extension (D : Value F) (E : Type) [Field E] [Algebra F E] :
    ∃ V : ValuationSubring E, D.Compatible V.valuation := by
  let φ := algebraMap F E
  let ψ := φ.comp D.scale.ring.subtype
  have ht : RingHom.ker ψ ≤ RingHom.ker D.scale.red := by
    have hi : Function.Injective ψ := φ.injective.comp D.scale.ring.subtype_injective
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from hi (ha.trans (map_zero _).symm),map_zero]
  have : (RingHom.ker D.scale.red).IsPrime := RingHom.ker_isPrime _
  obtain ⟨V,f,hf,hk⟩ := Witness.specialize_at ψ (RingHom.ker D.scale.red) ht
  have he (x : D.scale.ring) : (f x : E) = φ x := DFunLike.congr_fun hf x
  have hlo (x : F) (hx : D.high x 0) : V.valuation (φ x) ≤ 1 := by
    rw [← show (f (D.scale.inside hx) : E) = φ x from he _]
    exact (V.valuation_le_one_iff _).mpr (f _).property
  have hlt (x : F) (hx : 0 < D.v x) : V.valuation (φ x) < 1 := by
    let y := D.scale.inside (x := x) (fun _ => hx.le)
    rw [← show (f y : E) = φ x from he _]
    apply (V.valuation_lt_one_iff _).mp
    rw [← residue_eq_zero_iff]
    change y ∈ RingHom.ker ((residue V).comp f)
    rw [hk,RingHom.mem_ker]
    exact D.scale.vanishes y _ hx (fun _ => le_rfl)
  refine ⟨V,fun a b ha hb => ?_⟩
  change V.valuation (φ a) ≤ V.valuation (φ b) ↔ _
  have hp : 0 < V.valuation (φ a) := (V.valuation.pos_iff).mpr
    ((map_ne_zero_iff _ φ.injective).mpr ha)
  have hq : 0 < V.valuation (φ b) := (V.valuation.pos_iff).mpr
    ((map_ne_zero_iff _ φ.injective).mpr hb)
  constructor
  · intro h
    by_contra! hn
    have hh := hlt (b/a) (by rw [D.div hb ha]; exact sub_pos.mpr hn)
    rw [map_div₀,map_div₀,div_lt_iff₀ hp,one_mul] at hh
    exact hh.not_ge h
  intro h
  have hh := hlo (a/b) (fun _ => by rw [D.div ha hb]; exact sub_nonneg.mpr h)
  rwa [map_div₀,map_div₀,div_le_iff₀ hq,one_mul] at hh

def Matches (D : Value F) (W : Valuation E Γ) (x : E) (r : ℝ) :=
    ∃ n : ℕ, 0 < n ∧ ∃ a : F, a ≠ 0 ∧ W x ^ n = W (algebraMap F E a) ∧ D.v a = n*r

variable {W : Valuation E Γ} {D : Value F} {x y : E} {r s : ℝ}

theorem Matches.mul (h : D.Matches W x r) (g : D.Matches W y s) :
    D.Matches W (x*y) (r+s) := by
  obtain ⟨n,hn,a,ha,he,hv⟩ := h
  obtain ⟨m,hm,b,hb,hf,hw⟩ := g
  refine ⟨n*m,Nat.mul_pos hn hm,a^m * b^n,mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    ?_,?_⟩
  · rw [map_mul,mul_pow,pow_mul,he,mul_comm n m,pow_mul,hf,map_mul,map_mul,map_pow,
      map_pow,map_pow,map_pow]
  rw [D.mul (pow_ne_zero _ ha) (pow_ne_zero _ hb),D.pow ha,D.pow hb,hv,hw,Nat.cast_mul]
  ring

theorem Matches.compare (h : D.Matches W x r) (g : D.Matches W y s)
    (hc : D.Compatible W) (hl : W x ≤ W y) : s ≤ r := by
  obtain ⟨n,hn,a,ha,he,hv⟩ := h
  obtain ⟨m,hm,b,hb,hf,hw⟩ := g
  have ht := pow_le_pow_left₀ (show 0 ≤ W x from zero_le) hl (n*m)
  rw [pow_mul,he,mul_comm n m,pow_mul,hf,← map_pow,← map_pow,← map_pow,← map_pow] at ht
  have hh := (hc _ _ (pow_ne_zero m ha) (pow_ne_zero n hb)).mp ht
  rw [D.pow ha,D.pow hb,hv,hw,← mul_assoc,← mul_assoc,mul_comm (m:ℝ) n] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem Matches.eq (h : D.Matches W x r) (g : D.Matches W x s)
    (hc : D.Compatible W) : r = s :=
  le_antisymm (g.compare h hc le_rfl) (h.compare g hc le_rfl)

theorem lift [Algebra.IsAlgebraic F E] (hc : D.Compatible W) :
    ∃ v : Value E, ∀ x : F, v.v (algebraMap F E x) = D.v x := by
  have hx (x : E) : ∃ r : ℝ, (x = 0 → r = 0) ∧ (x ≠ 0 → D.Matches W x r) := by
    by_cases hz : x = 0
    · exact ⟨0,fun _ => rfl,fun h => (h hz).elim⟩
    obtain ⟨n,a,hn,_,he⟩ := W.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
    have ha : a ≠ 0 := by
      intro h
      rw [h,map_zero,map_zero] at he
      exact (pow_pos ((W.pos_iff).mpr hz) n).ne' he
    exact ⟨D.v a / n,fun h => (hz h).elim,
      fun _ => ⟨n,hn,a,ha,he,(mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne').symm⟩⟩
  choose v hv hw using hx
  refine ⟨⟨v,hv _ rfl,?_,?_⟩,?_⟩
  · exact fun h g => (hw _ (mul_ne_zero h g)).eq ((hw _ h).mul (hw _ g)) hc
  · intro x y h g e
    rcases le_total (W x) (W y) with hl|hl
    · exact (min_le_right _ _).trans ((hw _ e).compare (hw _ g) hc
        ((W.map_add x y).trans (max_le hl le_rfl)))
    exact (min_le_left _ _).trans ((hw _ e).compare (hw _ h) hc
      ((W.map_add x y).trans (max_le le_rfl hl)))
  intro x
  change v (algebraMap F E x) = D.v x
  by_cases h : x = 0
  · rw [h,map_zero,hv _ rfl,D.zero]
  exact (hw _ ((map_ne_zero_iff _ (algebraMap F E).injective).mpr h)).eq
    ⟨1,one_pos,x,h,pow_one _,by simp⟩ hc

theorem extend (D : Value F) (E : Type) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] :
    ∃ v : Value E, ∀ x : F, v.v (algebraMap F E x) = D.v x := by
  obtain ⟨_,hc⟩ := D.extension E
  exact lift hc

end Value

end BeyondBox.CurveValuation

end
