module

public import BeyondBox.CubicFourier.Galois
public import BeyondBox.CubicFourier.BranchSquare
public import BeyondBox.CubicFourier.Slopes
public import BeyondBox.CubicFourier.Branches

/-!
# Simultaneous geometric transitivity of the translated root covers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Icosahedron Polynomial

variable {k K L I : Type*} [Field k] [Field K] [Field L] [Algebra k[X] K]
  [IsFractionRing k[X] K] [Algebra K L]

omit [IsFractionRing k[X] K] in
theorem disc_vand (h3 : (3 : k) ≠ 0) (d c : k) (x : Fin 3 → L)
    (inj : Function.Injective x)
    (hr : ∀ a, aeval (x a) (FPoly (translate K d c)) = 0) :
    algebraMap K L (algebraMap k[X] K (disc d c)) = vand x ^ 2 := by
  let ψ : k →+* L := (algebraMap K L).comp ((algebraMap k[X] K).comp C)
  have h27 : (27 : L) ≠ 0 := by
    have h3' : (3 : L) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero_iff ψ ψ.injective).mpr h3
    rw [show (27 : L) = 3 ^ 3 by ring]
    exact pow_ne_zero _ h3'
  let u := algebraMap K L (translate K d c)
  have h (a : Fin 3) : F u (x a) = 0 := by
    simpa [FPoly, F, F₀, F₁, F₂, u, map_ofNat] using hr a
  have hv := vand_disc u x inj h
  have hs : algebraMap K L (algebraMap k[X] K (C (2^12 / 27^4 : k))) =
      2^12 / 27^4 := by
    change ψ _ = _
    rw [map_div₀, map_pow, map_pow, map_ofNat, map_ofNat]
  have hAB (f : k[X] → k[X]) (g : L → L)
      (he : ∀ x, algebraMap K L (algebraMap k[X] K (f x)) =
        g (algebraMap K L (algebraMap k[X] K x))) :
      algebraMap K L (algebraMap k[X] K (f (scaled d c))) = g u := he _
  have ha := hAB A₀ A₀ (fun x => by simp [A₀, map_ofNat])
  have hb := hAB B₀ B₀ (fun x => by simp [B₀, map_ofNat])
  unfold disc
  simp only [map_mul, map_pow, hs, ha, hb]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ h27), hv, mul_comm]

variable [IsGalois K L] [FiniteDimensional K L]

/-- Geometric transitivity over k(U) for any translated family whose
branch intercepts are all distinct. This treats subsets as well. -/
theorem cover_transitive [Fintype I]
    (s : Slopes k) (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (d c : I → k)
    (hd : ∀ i, d i ≠ 0)
    (sep : Function.Injective (fun t : I × Fin 4 => s.γ t.2 * d t.1 - c t.1))
    (x : I → Fin 3 → L) (inj : ∀ i, Function.Injective (x i))
    (roots : ∀ i z, aeval z (FPoly (translate K (d i) (c i))) = 0 ↔ ∃ a, z = x i a)
    (a b : I → Fin 3) (S : Finset I) :
    ∃ g : Gal(L/K), ∀ i ∈ S, g (x i (a i)) = x i (b i) := by
  let ψ : k →+* L := (algebraMap K L).comp ((algebraMap k[X] K).comp C)
  have h2' : (2 : L) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero_iff ψ ψ.injective).mpr h2
  refine simultaneous_roots h2' _ (fun i => translated_irreducible h2 h3 (hd i) (c i))
    x inj roots (fun i => algebraMap k[X] K (disc (d i) (c i))) ?_ ?_ a b S
  · exact fun i => disc_vand h3 _ _ (x i) (inj i) (fun j => (roots i _).mpr ⟨j,rfl⟩)
  · intro T hT
    simp_rw [fun i => disc_factors s (hd i) (c i)]
    refine independent_lines (fun i j => s.γ j * d i - c i) orderAt (fun i => scalar (d i))
      (fun i => scalar_ne h2 h3 (hd i)) 0 ⟨2,rfl⟩ ?_ T hT
    intro i j l h
    have hh : ((i,0) : I × Fin 4) = (j,l) := sep h
    exact Prod.mk.inj hh

variable {p : ℕ} [Fact p.Prime]

theorem good_rows [Fintype I] (s : Slopes k) (ι : ZMod p →+* k)
    (hp : 5 < p) (hm : p % 15 = 2) (b c : I → ZMod p)
    (hinj : Function.Injective fun i => (b i,c i)) :
    ∃ E : Finset (ZMod p), #E ≤ 4 * Fintype.card I + (4 * Fintype.card I) ^ 2 ∧
    ∀ D ∉ E, (∀ i, ι D + ι (b i) ≠ 0) ∧ Function.Injective
      (fun t : I × Fin 4 => s.γ t.2 * (ι D + ι (b t.1)) - ι (c t.1)) := by
  obtain ⟨E,hE,he⟩ := exceptional_lines ι ι.injective (univ : Finset (I × Fin 4))
    (fun t => b t.1) (fun t => c t.1) (fun t => s.γ t.2)
    (fun t _ => private_slope ι ι.injective hp hm _ (s.branch t.2))
    (fun _ _ _ _ h e => Prod.ext (hinj e) (s.inj h))
  refine ⟨E,by simpa [Fintype.card_prod, Nat.mul_comm] using hE,?_⟩
  intro D h
  obtain ⟨hd,hs⟩ := he D h
  refine ⟨fun i => ?_,fun t t' ht => hs (mem_univ t) (mem_univ t') ht⟩
  rw [← map_add]
  exact (map_ne_zero_iff ι ι.injective).mpr (hd (i,0) (mem_univ _))

/-- Generic branch lines with D the independent variable X. -/
theorem good_plane (s : Slopes k) (ι : ZMod p →+* k)
    (hp : 5 < p) (hm : p % 15 = 2) (b c : I → ZMod p)
    (hinj : Function.Injective fun i => (b i,c i)) :
    Function.Injective (fun t : I × Fin 4 =>
      C (s.γ t.2) * (X + C (ι (b t.1))) - C (ι (c t.1))) := by
  intro t u h
  have he := congrArg (fun f : k[X] => f.coeff 1) h
  have he' : s.γ t.2 = s.γ u.2 := by simpa [mul_add] using he
  have he0 := congrArg (Polynomial.eval 0) h
  apply Prod.ext _ (s.inj he')
  apply hinj
  by_contra e
  apply private_parallel ι ι.injective _ (private_slope ι ι.injective hp hm _ (s.branch t.2))
    _ _ _ _ e 0
  simpa [he'] using he0

end BeyondBox.CubicFourier
