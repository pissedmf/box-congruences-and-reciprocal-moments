module

public import BeyondBox.CubicSurface.Form

/-!
# Transferring the generic translated monodromy to the integral surface
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open Polynomial CubicFourier Icosahedron

variable {Ω E K L : Type} [Field Ω] [Field E] [Field K] [Field L]

theorem lift_A (s : Slopes Ω) {A : Type} [CommRing A] (f : Ω →+* A) (x : A) :
    A₀ x = (x - f (s.γ 0)) * (x - f (s.γ 1)) := by
  simpa [A₀,map_ofNat] using congrArg (eval₂RingHom f x) (s.A' X)

theorem lift_B (s : Slopes Ω) {A : Type} [CommRing A] (f : Ω →+* A) (x : A) :
    B₀ x = (x - f (s.γ 2)) * (x - f (s.γ 3)) := by
  simpa [B₀,map_ofNat] using congrArg (eval₂RingHom f x) (s.B' X)

def liftSlopes (s : Slopes Ω) (f : Ω →+* E) : Slopes E :=
  ⟨fun i => f (s.γ i),f.injective.comp s.inj,lift_A s f,lift_B s f,
    lift_A s (Polynomial.C.comp f),lift_B s (Polynomial.C.comp f)⟩

section Unscale

variable (K L : Type) [Field K] [Field L] [Algebra E[X] K] [Algebra K L]

private theorem translate_eq (d c : E) :
    algebraMap K L (translate K d c) =
      (algebraMap K L (algebraMap E[X] K X) + Chart.push E K L c) / Chart.push E K L d := by
  unfold translate
  rw [map_add,map_mul,map_add,map_mul]
  change Chart.push E K L d⁻¹ * _ + Chart.push E K L (c / d) = _
  rw [map_inv₀,map_div₀]
  simp only [div_eq_mul_inv]
  ring

private theorem normalized_root (d c : E) (hd : d ≠ 0) (v : L) :
    aeval v (FPoly (translate K d c)) = 0 ↔
    R (Chart.push E K L d) (algebraMap K L (algebraMap E[X] K X) + Chart.push E K L c)
      (v * (Chart.push E K L d) ^ 3) = 0 := by
  have h := (map_ne_zero_iff _ (Chart.push E K L).injective).mpr hd
  rw [R_eq _ _ _ h,mul_div_cancel_right₀ _ (pow_ne_zero _ h),mul_eq_zero,
    or_iff_right (pow_ne_zero 9 h),← translate_eq]
  simp [FPoly,F,F₀,F₁,F₂,map_ofNat]

end Unscale

variable {p : ℕ} [Fact p.Prime]

/-- The private branch lines persist over the fraction field in D.
Transitivity for the normalized roots then transports under V ↦ V/D³. -/
theorem transitive (ι : ZMod p →+* Ω) (b : Fin 4 → ZMod p × ZMod p)
    (s : Slopes Ω) (hp : 5 < p) (hm : p % 15 = 2) (hb : Function.Injective b)
    (h2 : (2 : Ω) ≠ 0) (h3 : (3 : Ω) ≠ 0) : (system b).transitive ι := by
  intro E K L _ _ _ _ _ _ _ _ _ _ x hx hr a b'
  let μ := algebraMap Ω[X] E
  let φ := μ.comp Polynomial.C
  let η := Chart.constants ι E
  let ψ := Chart.push E K L
  let d (i : Fin 4) := μ X + η (b i).1
  let c (i : Fin 4) := η (b i).2
  have hd (i : Fin 4) : d i ≠ 0 := by
    change μ X + μ (C (ι (b i).1)) ≠ 0
    rw [← map_add]
    intro h
    have he := (map_eq_zero_iff μ (IsFractionRing.injective Ω[X] E)).mp h
    simpa using congrArg (fun f : Ω[X] => f.coeff 1) he
  have hs : Function.Injective
      (fun t : Fin 4 × Fin 4 => (liftSlopes s φ).γ t.2 * d t.1 - c t.1) := by
    intro t u h
    apply good_plane s ι hp hm (fun i => (b i).1) (fun i => (b i).2) hb
    apply IsFractionRing.injective Ω[X] E
    simp only [map_sub,map_mul,map_add]
    exact h
  let y (i : Fin 4) (j : Fin 3) := x i j / ψ (d i) ^ 3
  have hd' (i : Fin 4) : ψ (d i) ^ 3 ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff ψ ψ.injective).mpr (hd i))
  have hy (i) : Function.Injective (y i) := by
    intro j l h
    exact hx i ((div_left_inj₀ (hd' i)).mp h)
  have he (i v) : aeval v (FPoly (translate K (d i) (c i))) = 0 ↔ ∃ j, v = y i j := by
    rw [normalized_root K L _ _ (hd i)]
    have h := hr i (v * ψ (d i) ^ 3)
    unfold Chart.generic at h
    simp only [system,cubic_eq] at h
    rw [h]
    exact exists_congr fun j => (eq_div_iff (hd' i)).symm
  have h2' : (2 : E) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero_iff φ φ.injective).mpr h2
  have h3' : (3 : E) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero_iff φ φ.injective).mpr h3
  obtain ⟨g,hg⟩ := cover_transitive (liftSlopes s φ) h2' h3' d c hd hs y hy he a b' univ
  refine ⟨g,fun i => ?_⟩
  have h := hg i (mem_univ _)
  have hg' : g (ψ (d i)) = ψ (d i) := g.commutes _
  unfold y at h
  rw [map_div₀,map_pow,hg'] at h
  exact (div_left_inj₀ (hd' i)).mp h

end BeyondBox.CubicSurface
