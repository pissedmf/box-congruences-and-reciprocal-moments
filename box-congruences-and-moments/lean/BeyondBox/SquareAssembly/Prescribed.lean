module

public import BeyondBox.SquareAssembly.Support
public import BeyondBox.CubicWeights.Tent
public import BeyondBox.SquareSieve.Family

/-!
# One fixed tent on the certified box and a uniform modulus range
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAssembly

open Filter SquareSieve CubicFourier CubicWeights

/-- The same width works for all scales, residue classes and primes. -/
def width := min radius 1

theorem width_pos : 0 < width := lt_min radius_pos zero_lt_one
theorem width_le : width ≤ 1 := min_le_right _ _

theorem clip_eq : weight (window width) = W width := by
  funext H x
  obtain ⟨h₀,h₁⟩ := W_range width_pos H x
  change min 1 (max 0 (W width H x)) = W width H x
  rw [max_eq_right h₀,min_eq_right h₁]

variable {hard : Bool} {κ l : ℝ}

theorem tent_matches :
    ∀ᶠ H : ℝ in atTop, ∀ Q, Qrange H κ Q → Matches samples (W width) H Q := by
  apply supported_matches
  intro H hH x hx
  obtain ⟨hd,hu,hv⟩ := W_support width_pos hH hx
  have h : width ≤ radius := min_le_left _ _
  exact ⟨hd.trans_le h,hu.trans_le h,hv.trans_le h⟩

structure Margins (hard : Bool) (κ l : ℝ) : Prop where
  lo : 5 / 4 < κ
  hi : κ < 25 / 16
  pos : 0 < l
  small : l < 1 / 100
  square : hard = true → 3 / 2 < κ ∧ 5 * l < 25 / 8 - 2 * κ
  period : hard = false → 2 * l ≤ 3 - 2 * κ

theorem margins (h : (if hard then 3 / 2 else 5 / 4) < κ)
    (h' : κ < (if hard then 25 / 16 else 3 / 2)) : ∃ l, Margins hard κ l := by
  cases hard with
  | false =>
    obtain ⟨l,hl,hs,hp⟩ := period_margin (κ := κ) h'
    refine ⟨l,h,?_,hl,hs,fun e => (by cases e),fun _ => hp⟩
    exact lt_trans h' (by norm_num)
  | true =>
    obtain ⟨l,hl,hs,hq⟩ := square_margin (κ := κ) h'
    refine ⟨l,?_,h',hl,hs,fun _ => ⟨h,hq⟩,fun e => (by cases e)⟩
    exact lt_trans (by norm_num) h

/-- The precise rectangular data before forming any congruence estimate. -/
def Rectangles (hard : Bool) (κ l : ℝ) : Prop :=
  ∃ M : ℝ, ∃ d : ℕ, 0 < M ∧ ∀ᶠ H : ℝ in atTop, ∀ p q r : ℕ,
    ∀ hp : BoxPrime H (7 / 16) p, ∀ hq : BoxPrime H (3 / 8) q,
    ∀ hr : BoxPrime H (κ - 13 / 16) r, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ H ^ l →
    m.Coprime (p*q*r) → ∀ a : Triple, ∃ R : Rectangle (W width) H m a,
      Nonempty (@BoxModel _ _ _ _ R p q r ⟨hp.1⟩ ⟨hq.1⟩ ⟨hr.1⟩ hard M (width ^ 3) d)

theorem Margins.family (h : Margins hard κ l) (R : Rectangles hard κ l) :
    BoxFamily hard samples (weight (window width)) κ l (width ^ 3) := by
  rw [clip_eq]
  exact ⟨h.lo,h.hi,h.pos,h.small,h.square,h.period,tent_matches,R⟩

def Margins.analysis (h : Margins hard κ l) (R : Rectangles hard κ l) :
    Analysis hard κ where
  W := window width
  l := l
  c := width ^ 3
  hc := pow_pos width_pos _
  family := (h.family R).family

/-- The two height comparisons at the exponents used by the sieve. -/
def Presentations (hard : Bool) (a : ℕ) :=
  ∀ κ : ℝ, (if hard then 3 / 2 else 5 / 4) < κ →
    κ < (if hard then 25 / 16 else 3 / 2) → Nonempty (Charts a κ)

variable {a : ℕ}

/-- The complete-period case and the strict square range share the same
actual triples and the same global weight. -/
theorem inputs (g : Presentations hard a)
    (R : ∀ κ l : ℝ, Margins hard κ l → Rectangles hard κ l) :
    Inputs hard a := by
  intro κ hκ hk
  obtain ⟨l,hl⟩ := margins (hard := hard) hκ hk
  exact ⟨g κ hκ hk,⟨hl.analysis (R κ l hl)⟩⟩

end BeyondBox.SquareAssembly
