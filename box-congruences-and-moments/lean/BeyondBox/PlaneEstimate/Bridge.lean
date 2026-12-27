module

public import BeyondBox.PlaneEstimate.Tests
public import BeyondBox.PlaneEstimate.Normalized
public import BeyondBox.ArithmeticChart.Freiman
public import BeyondBox.ArithmeticChart.ScalarMin
public import BeyondBox.ExpansionReduction.Scale

/-!
# The regular-site estimate with the area factor
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.PlaneEstimate

open BeyondBox.BaseCase BeyondBox.ExpansionReduction

variable {D : Fin 2 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {d k p : ℕ} [Fact p.Prime]

theorem prime_bound (h : StrictBoxes D d) : PrimeInput D (chart d).family window 3 := by
  intro α ha N hN v hs
  obtain ⟨k,C,hC,hq⟩ := normalize h α ha (net_positive (by decide : 0 < 3) hN v)
    (net_rational v) (net_sum hN v hs)
  refine ⟨k,C,hC,?_⟩
  rintro p hp a R ⟨c,rfl⟩ g hw hd b E hs' hu
  exact hq p a (eqn (d := d) c) (degree_eqn _) g hw hd b E hs'
    (fun x hx => (pass_iff (d := d) c _).mp (hu x hx))

abbrev Rank (r : ℕ) := ArithmeticChart.expanded PlaneRows (fun _ => r)

def Additive : Prop :=
  ∀ k : ℕ, ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ArithmeticChart.GreenRuzsa Unit k r C

theorem from_strict (h : StrictBoxes D d) {C : Fin 2 → ℝ} (hc : ∀ i, 0 ≤ C i)
    (hp : ProgressionCover D PlaneRows C k) {δ : ℝ} (he : 0 < δ) :
    SetEstimate PlaneRows window (chart d).family k δ :=
  BaseCase.transfer he hc hp
    (ArithmeticChart.measured_grid degree_window (decreasing d) (prime_bound h) he)

def pair (x : ZMod p × ZMod p) : Fin 2 → ZMod p := ![x.1,x.2]

def rows (x : ZMod p × ZMod p) : Values PlaneRows p := fun i _ => pair x i

omit [Fact p.Prime] in
theorem rows_injective : Function.Injective (rows (p := p)) :=
  fun _ _ h => Prod.ext (congrFun (congrFun h 0) ()) (congrFun (congrFun h 1) ())

def data (A B : Finset (ZMod p)) (i : Fin 2) : Finset ℤ := lifts (![A,B] i)

theorem projected {A B : Finset (ZMod p)} {E : Finset (ZMod p × ZMod p)}
    (he : E ⊆ A ×ˢ B) :
    E.image rows ⊆ Fintype.piFinset (singleSets p (data A B)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp (he hx)
  apply Fintype.mem_piFinset.mpr
  intro i
  have h : pair x i ∈ ![A,B] i := by fin_cases i; exact ha; exact hb
  exact mem_image.mpr ⟨_,mem_image_of_mem (fun z : ZMod p => (z.val:ℤ)) h,
    funext fun _ => cast_lift _⟩

theorem data_good {A B : Finset (ZMod p)} (ha : Small A k) (hb : Small B k)
    (i : Fin 2) : (data A B i).Nonempty ∧ Doubling (singleSets p (data A B) i) k := by
  have hs : Small (![A,B] i) k := by fin_cases i; exact ha; exact hb
  refine ⟨hs.1.image _,ArithmeticChart.doubling_row _ i ?_⟩
  rw [data,ArithmeticChart.residue_lifts,ArithmeticChart.smallDoubling]
  exact_mod_cast hs.2

theorem data_size (A B : Finset (ZMod p)) :
    size (singleSets p (data A B)) = (A.card:ℝ)*B.card := by
  rw [single_size (S := data A B) (p := p) (fun _ => lifts_inj _),card_box,Fin.prod_univ_two]
  simp [data]

theorem data_shape {A B : Finset (ZMod p)} (ha : Small A k) (hb : Small B k) :
    ∃ θ, Admissible window θ ∧ shape (singleSets p (data A B)) θ =
      max 1 ((A.card:ℝ) * B.card / p) := by
  have hn (i : Fin 2) := (data_good ha hb i).1
  let H := fun i => ((data A B i).card:ℝ)
  obtain ⟨θ,hθ,he⟩ := ArithmeticChart.product_cost_optimal (H := H) p
    (fun i => Nat.one_le_cast.mpr (hn i).card_pos)
  refine ⟨θ,hθ,?_⟩
  rw [single_shape (S := data A B) (p := p) (fun _ => lifts_inj _)]
  have hv : vol H univ = (A.card:ℝ) * B.card := by
    simp [vol,H,Fin.prod_univ_two,data]
  rw [← hv,← he]
  exact prod_congr rfl fun i _ => prime_phi _ (hn i) (lifts_inj _) _

def RegularBound (d k : ℕ) (δ : ℝ) : Prop :=
  ∃ (l : ℕ) (C : ℝ), 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Small A k → Small B k → ∀ (G : MvPolynomial (Fin 2) (ZMod p)), G.totalDegree ≤ d →
    ∀ E ⊆ A ×ˢ B, (∀ x ∈ E, Regular l G (pair x)) →
      (E.card : ℝ) ≤ C * ((A.card:ℝ)*B.card)^δ * (1 + (A.card:ℝ)*B.card/p)

theorem regular_bound {δ : ℝ} (h : SetEstimate PlaneRows window (chart d).family k δ) :
    RegularBound d k δ := by
  obtain ⟨l,C,h⟩ := h
  refine ⟨l,max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro p hp A B ha hb G hG E he hu
  obtain ⟨c,rfl⟩ := realize hG
  obtain ⟨θ,hθ,hs⟩ := data_shape ha hb
  have hq := h p (singleSets p (data A B)) (fun i => (data_good ha hb i).1.image _)
    (fun i => (data_good ha hb i).2) _ ⟨c,rfl⟩ (E.image rows) (projected he)
    (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (pass_iff c _).mpr (hu x hx)) θ hθ
  rw [hs,card_image_of_injective _ rows_injective,data_size] at hq
  refine hq.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one))
    (zero_le_one.trans (le_max_left _ _)) (by positivity))

end BeyondBox.PlaneEstimate
