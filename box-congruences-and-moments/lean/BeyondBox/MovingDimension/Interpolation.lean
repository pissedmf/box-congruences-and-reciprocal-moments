module

public import BeyondBox.MovingDimension.Neighborhood

/-!
# Interpolation of moving-center counts on the two geometric grids
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

def side (s : ℕ → Finset ι) (ξ : ι → ℝ) (y : ℝ) (neg : Bool) (N : ℕ) (p : ℝ) :=
  count (s N) ξ y (left neg p) p

theorem side_mono (hs : Monotone s) (ξ : ι → ℝ) (y : ℝ) (neg : Bool)
    (hm : M ≤ N) (hp : p ≤ q) : side s ξ y neg M p ≤ side s ξ y neg N q := by
  refine count_mono (hs hm) ?_
  rintro i _ ⟨z,hz⟩
  refine ⟨z,?_⟩
  cases neg <;> simp [left] at hz ⊢ <;> constructor <;> linarith

def Good (s : ℕ → Finset ι) (ξ : ι → ℝ) (y δ c : ℝ) (neg : Bool) (N : ℕ) (p : ℝ) :=
  y ∉ deviation s ξ N (left neg p) p (δ*c)

theorem Good.bounds {neg : Bool} (h : Good s ξ y δ c neg N p)
    (hδ : 0 < δ) (hc : 0 < c) (hp : 0 < p)
    (hl : (1-δ)*c*N^2 ≤ (s N).card) (hu : ((s N).card:ℝ) ≤ (1+δ)*c*N^2) :
    (1/2-2*δ)*((N:ℝ)^2*p) ≤ side s ξ y neg N p / (2*c) ∧
    side s ξ y neg N p / (2*c) ≤ (1/2+2*δ)*((N:ℝ)^2*p) := by
  change ¬ δ*c*N^2*p ≤ |side s ξ y neg N p - (s N).card*p| at h
  rw [not_le,abs_lt] at h
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have hh : 0 ≤ δ*c*N^2*p := by positivity
  constructor <;> linarith [mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonneg_right hu hp.le]

def Grid (s : ℕ → Finset ι) (ξ : ι → ℝ) (y γ δ c : ℝ) (neg : Bool) (T : ℕ → ℝ) :=
  ∀ᶠ j : ℕ in atTop, ∀ i ∈ mesh γ (T j),
    Good s ξ y δ c neg (size γ j) (width γ i) ∧
    Good s ξ y δ c neg (size γ (j+1)) (width γ i)

variable {neg : Bool} {S T : ℕ → ℝ}

theorem Grid.interpolate (h : Grid s ξ y γ δ c neg T) (hs : Monotone s)
    (hc : 0 < c) (hcard : Growth s c) (hg : 1 < γ) (h₂ : γ ≤ 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hf : Fits γ S T) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/4 → p⁻¹ ≤ S N →
      (1/2-2*δ)/γ^3 ≤ side s ξ y neg N p / (2*c) / (N^2*p) ∧
      side s ξ y neg N p / (2*c) / (N^2*p) ≤ (1/2+2*δ)*γ^5 := by
  have h₀ := zero_lt_one.trans hg
  have he := (sized hg).eventually (hcard.eventually_bounds hc hδ)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hf.and (h.and (he.and
    ((tendsto_add_atTop_nat 1).eventually (he.and (size_refined hg))))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (γ^k))]
    with N hN p hp hl ht
  have hn : γ^k ≤ (N:ℝ) := hN
  have hnp := (pow_pos h₀ k).trans_le hn
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_pow₀ hg.le).trans hn) hg
  have hjk : k ≤ j := le_of_not_gt (fun hlt => hj'.not_ge
    ((pow_le_pow_right₀ hg.le hlt).trans hn))
  obtain ⟨fit,ck,he₁,he₂,hr⟩ := hk _ hjk
  obtain ⟨h₁,h₂',ha,hb⟩ := sized_bounds hg hj hj' hr
  obtain ⟨i,hi,hi',hlo,hup,hu,hv⟩ := bracket hg h₂ hp hl
    ((mul_le_mul_of_nonneg_left ht h₀.le).trans (fit N hj hj'))
  have hx := ((ck _ hi').1.bounds hδ hc (width_pos hg _) he₁.1 he₁.2).1.trans
    (div_le_div_of_nonneg_right (side_mono hs ξ y neg h₁ hlo) (by positivity))
  have hy := (div_le_div_of_nonneg_right (side_mono hs ξ y neg h₂' hup)
    (by positivity : 0 ≤ 2*c)).trans
      ((ck _ hi).2.bounds hδ hc (width_pos hg _) he₂.1 he₂.2).2
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ γ^3))
    trans (1/2-2*δ)*((γ*(size γ j:ℝ))^2*(γ*width γ (i+1)))
    · have hh : 0 ≤ 1/2-2*δ := by linarith
      gcongr
    exact le_of_eq (by ring)
  refine hy.trans ?_
  trans (1/2+2*δ)*((γ^2*N)^2*(γ*p))
  · have hw := width_pos hg i
    gcongr
  exact le_of_eq (by ring)

end BeyondBox.MovingDimension
