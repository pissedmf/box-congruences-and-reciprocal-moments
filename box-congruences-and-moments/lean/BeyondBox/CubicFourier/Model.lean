module

public import BeyondBox.CubicFourier.CRT
public import BeyondBox.CubicFourier.Grid
public import Mathlib.Tactic.FunProp

/-!
# Assembling the Poisson formula from one-dimensional progressions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Filter Topology SquareAlgebra

def signed (s : Bool) (n : ℕ) : ℤ := if s then (n + 1 : ℕ) else -((n + 1 : ℕ) : ℤ)

variable {N : ℕ} [NeZero N]

def wave (N : ℕ) [NeZero N] (h : ℤ) (z : ZMod N) : ℂ := ZMod.stdAddChar (z * (h : ZMod N))

/-- The ordinary one-dimensional Poisson formula in a class z modulo N.
The sum in V has already been divided by H cubed over mN. -/
structure PoissonLine (N : ℕ) [NeZero N] (H m Q M : ℝ) where
  mass : ZMod N → ℂ
  main : ℂ
  hat : Bool → ℕ → ℂ
  bound : ‖main‖ ≤ M
  smooth : ∀ s n, ‖hat s n‖ * (1 + ((n : ℝ) + 1) * H ^ 3 / (m * Q ^ 2)) ^ 2 ≤ M
  line : ∀ z : ZMod N, Tendsto (fun k => main * wave N 0 z +
    ((∑ n ∈ range k, hat true n * wave N (signed true n) z) +
      ∑ n ∈ range k, hat false n * wave N (signed false n) z)) atTop (𝓝 (mass z))

variable {X : Type*} [AddCommGroup X] {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]

namespace Grid

def localRoots (T : Grid X p q r) (x : X) : Finset (Slots p q r) :=
  (roots (T.first.atPoint x) ×ˢ roots (T.second.atPoint x)) ×ˢ roots (T.third.atPoint x)

def assemble (T : Grid X p q r) (L : ℝ) (E : Slots p q r ≃+* ZMod N) (m v : ZMod N) :
    (ZMod N → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ x ∈ T.S, T.w x * ∑ z ∈ allowed E m v (T.localRoots x), f z) / (L : ℂ) ^ 2
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, mul_add, add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    rw [← mul_div_assoc, mul_sum]
    exact congrArg (fun t : ℂ => t / (L : ℂ) ^ 2) (sum_congr rfl fun _ _ => by ring)

theorem assemble_wave (T : Grid X p q r) (L : ℝ) (E : Slots p q r ≃+* ZMod N)
    (m v u : ZMod N) (hm : m * u = 1) :
    ∃ a : ZMod (p ^ 2), ∃ b : ZMod (q ^ 2), ∃ c : ZMod (r ^ 2), reduce r c ≠ 0 ∧
    ∀ h : ℤ, T.assemble L E m v (wave N h) =
      ZMod.stdAddChar ((-v * u) * (h : ZMod N)) * T.value L ((h : ZMod (p ^ 2)) * a) ((h : ZMod (q ^ 2)) * b) ((h : ZMod (r ^ 2)) * c) := by
  obtain ⟨a,b,c,_,_,hc,hcrt⟩ := crt_sum E m u hm
  refine ⟨a,b,c,hc, fun h => ?_⟩
  let t := ZMod.stdAddChar ((-v * u) * (h : ZMod N))
  change (∑ x ∈ T.S, T.w x * ∑ z ∈ allowed E m v (T.localRoots x), wave N h z) /
    (L : ℂ) ^ 2 = t * _
  rw [value, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold localRoots wave Site.factor G t
  rw [hcrt]
  ring

theorem assemble_limit (T : Grid X p q r) (L : ℝ) (E : Slots p q r ≃+* ZMod N)
    (m v : ZMod N) {H Q m' M : ℝ} (P : PoissonLine N H m' Q M) :
    Tendsto (fun k => T.assemble L E m v (P.main • wave N 0 +
      ((∑ n ∈ range k, P.hat true n • wave N (signed true n)) +
        ∑ n ∈ range k, P.hat false n • wave N (signed false n)))) atTop
      (𝓝 (T.assemble L E m v P.mass)) := by
  have he : Tendsto (fun k => P.main • wave N 0 +
      ((∑ n ∈ range k, P.hat true n • wave N (signed true n)) +
        ∑ n ∈ range k, P.hat false n • wave N (signed false n))) atTop (𝓝 P.mass) := by
    exact tendsto_pi_nhds.mpr fun z => by
      have es (s : Bool) (k : ℕ) :
          (∑ n ∈ range k, P.hat s n • wave N (signed s n)) z =
          ∑ n ∈ range k, P.hat s n * wave N (signed s n) z := by
        induction k with
        | zero => simp
        | succ k ih => simp only [sum_range_succ, Pi.add_apply, ih, Pi.smul_apply, smul_eq_mul]
      simp only [Pi.add_apply, Pi.smul_apply, es, smul_eq_mul]
      exact P.line z
  have hc : Continuous (T.assemble L E m v) := by
    change Continuous (fun f : ZMod N → ℂ =>
      (∑ x ∈ T.S, T.w x * ∑ z ∈ allowed E m v (T.localRoots x), f z) / (L : ℂ) ^ 2)
    fun_prop
  exact (hc.tendsto _).comp he

private theorem signed_frequency {n : ℕ} (c : ZMod (n ^ 2)) (s : Bool) (h : ℕ) :
    (signed s h : ZMod (n ^ 2)) * c = frequency c s h := by
  cases s <;> simp [signed, frequency]
  ring

theorem toSpectrum (T : Grid X p q r) (E : Slots p q r ≃+* ZMod N)
    (m v u : ZMod N) (hm : m * u = 1) {H Q m' M c A : ℝ} (P : PoissonLine N H m' Q M)
    (hr : ‖P.main * T.plain (H / m') - c‖ ≤ M / (H / m'))
    (count : T.assemble (H / m') E m v P.mass = (A : ℂ)) :
    ∃ a : ZMod (p ^ 2), ∃ b : ZMod (q ^ 2), ∃ k : ZMod (r ^ 2), reduce r k ≠ 0 ∧
      Nonempty (Spectrum H m' Q c M A (T.value (H / m') 0 0 0)
        (T.plain (H / m')) (T.mode (H / m') a b k)) := by
  obtain ⟨a,b,k,hk,hcrt⟩ := T.assemble_wave (H / m') E m v u hm
  let z := fun s n => ZMod.stdAddChar ((-v * u) * (signed s n : ZMod N))
  refine ⟨a,b,k,hk,⟨P.main,fun s n => P.hat s n * z s n,P.bound,?_,hr,?_⟩⟩
  · intro s n
    simpa [z, ZMod.stdAddChar_apply] using P.smooth s n
  · have he := T.assemble_limit (H / m') E m v P
    rw [count] at he
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hcrt, Int.cast_zero, zero_mul,
      mul_zero, AddChar.map_zero_eq_one, one_mul, signed_frequency] at he
    simpa only [z, mode, mul_assoc] using he

end Grid

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open SquareAlgebra

variable {X : Type*} [AddCommGroup X]
variable {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]

/-- The data at one progression. The fallback proof omits the square-prime
completion input entirely. The weight parameter M and the degree bound d are uniform. -/
structure Model (hard : Bool) (X : Type*) [AddCommGroup X]
    (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (H Q : ℝ) (m : ℕ) (κ l c M A : ℝ) (d : ℕ) where
  grid : Grid X p q r
  origin : ZMod ((p*q*r)^2)
  crt : Slots p q r ≃+* ZMod ((p*q*r)^2)
  ordinary : Grid.Ordinary grid H m M
  square : hard = true → Grid.Hard grid H m l M d
  line : PoissonLine ((p*q*r)^2) H m Q M
  riemann : ‖line.main * grid.plain (H / m) - c‖ ≤ M / (H / m)
  count : grid.assemble (H / m) crt m origin line.mass =
    ((A / (H ^ 5 / (Q ^ 2 * (m : ℝ) ^ 3)) : ℝ) : ℂ)

def rate (M : ℝ) (d : ℕ) :=
  totalCost M (27 * M + loss M (terminalLoss M d)) (3 * loss M (zeroLoss M M))

theorem rate_pos {M : ℝ} (d : ℕ) (hM : 0 < M) : 0 < rate M d := by
  have ht := loss_nonneg hM.le (show 0 ≤ terminalLoss M d by unfold terminalLoss; positivity)
  have hz := loss_nonneg hM.le (show 0 ≤ zeroLoss M M by unfold zeroLoss; positivity)
  exact totalCost_pos hM (by positivity) (by positivity)

variable {H Q κ l c M A : ℝ} {m : ℕ} {hard : Bool} {d : ℕ}

theorem model_bound (P : Model hard X p q r H Q m κ l c M A d)
    (hH : 1 ≤ H) (hm : (0 : ℝ) < m) (hm' : (m : ℝ) ≤ H ^ l) (hQ : 0 < Q) (hQ' : Q ≤ 8 * H ^ κ)
    (hcop : m.Coprime (p*q*r)) (hp : Grid.InBand H p) (hq : Grid.InBand H q) (hr : Grid.InBand H r)
    (hr₁ : H ^ (κ - 13 / 16) ≤ r) (hr₂ : (r : ℝ) ≤ 2 * H ^ (κ - 13 / 16))
    (hl : 0 < l) (hu : l < 1 / 100)
    (hh : hard = true → 3 / 2 < κ ∧ 5 * l < 25 / 8 - 2 * κ)
    (he : hard = false → 2 * l ≤ 3 - 2 * κ) :
    |A - c * H ^ 5 / (Q ^ 2 * (m : ℝ) ^ 3)| ≤ rate M d * H ^ (-l) * H ^ 5 / (Q ^ 2 * (m : ℝ) ^ 3) := by
  let u := ZMod.unitOfCoprime m (hcop.pow_right 2)
  have hm0 : (m : ZMod ((p*q*r)^2)) * ↑u⁻¹ = 1 := by
    have he : (u : ZMod ((p*q*r)^2)) = m := ZMod.coe_unitOfCoprime _ _
    rw [← he]
    exact u.mul_inv
  obtain ⟨a,b,k,hk,⟨series⟩⟩ :=
    P.grid.toSpectrum P.crt m P.origin ↑u⁻¹ hm0 P.line P.riemann P.count
  have hM := P.ordinary.W₁.hM
  have hL : 0 < H / m := div_pos (by linarith) hm
  have ht := loss_nonneg hM (show 0 ≤ terminalLoss M d by unfold terminalLoss; positivity)
  have hz := loss_nonneg hM (show 0 ≤ zeroLoss M M by unfold zeroLoss; positivity)
  have hnear (h : hard = true) (s : Bool) (n : ℕ) (hn : (n : ℝ) + 1 < low H) :
      ‖P.grid.mode (H / m) a b k s n‖ ≤
        (27 * M + loss M (terminalLoss M d)) * delta H l := by
    have hb := hh h
    refine (Grid.hard_bound (P.square h) hH hm hm' hb.1 (by linarith [hb.2])
      hl hp.1 hq.1 hr.1 hr₁ hr₂ a b k hk s n hn).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.rpow_nonneg (by linarith) _)
  have hc := spectrum_error hH hm hm' hQ hQ' hl hu hh he hM
    (by positivity : 0 ≤ 27 * M + loss M (terminalLoss M d))
    (by positivity : 0 ≤ 3 * loss M (zeroLoss M M)) series
    (Grid.ordinary_bound P.ordinary hH hm hm' hu hp hq hr)
    (fun _ _ => (P.grid.trivial_bound hL P.ordinary.W₁.hS hp.1 hq.1 hr.1 _ _ _).trans
      (le_add_of_nonneg_right ht)) hnear
  have h0 : 0 < H := by linarith
  have hs : 0 < H ^ 5 / (Q ^ 2 * (m : ℝ) ^ 3) := by positivity
  have e : A - c * H ^ 5 / (Q ^ 2 * (m : ℝ) ^ 3) =
      (A / (H ^ 5 / (Q ^ 2 * (m : ℝ) ^ 3)) - c) * (H ^ 5 / (Q ^ 2 * (m : ℝ) ^ 3)) := by
    rw [sub_mul, div_mul_cancel₀ A hs.ne']
    ring
  rw [e, abs_mul, abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_right hc hs.le).trans_eq (by unfold rate; ring)

end BeyondBox.CubicFourier
