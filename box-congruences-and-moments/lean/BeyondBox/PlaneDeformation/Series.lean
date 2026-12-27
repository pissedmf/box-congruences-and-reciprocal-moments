module

public import BeyondBox.PlaneDeformation.Chop
public import BeyondBox.PlaneGlobal.Original

/-!
# Orders of marked lines and the linear maps of coefficients
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Contact PowerSeries

variable {k : Type} [Field k] {D : Index → Type} [∀ i, Fintype (D i)]
  {r N : ℕ} {θ μ : Index → ℝ} {n : Index → ℕ}

/-- Local minimum orders of a nonzero rational vector in a modified
bundle. The slope is a bound for the saturated line. Where a minimum
is taken in a quotient coordinate, its order plus the two denominators
bounds the numerator order, by integrality of the forward frame map. -/
structure Line {C : Type} (m b : C → ℕ) (N : ℕ) (θ μ : ℝ)
    (f : C → PowerSeries k) where
  α : Type
  ν : α →₀ ℤ
  bound : ((∑ p ∈ ν.support, ν p : ℤ) : ℝ) ≤ μ
  marks : Fin (Contact.marks μ) ↪ α
  zeros : ∀ i, 1 ≤ ν (marks i)
  split : ∀ p, 0 ≤ ν p ∨ ∃ c, ∃ s : ℕ, (s:ℝ) = θ * ((m c - N * b c : ℕ) : ℝ) ∧
    ∀ t : ℕ, X ^ t ∣ f c → (t:ℤ) ≤ ν p + b c + s

namespace Line

variable {C : Type} {m b : C → ℕ} {t u : ℝ} {f : C → PowerSeries k}

theorem obstruction (H : Line m b N t u f)
    (h : ∀ c, ∀ s : ℕ, (s:ℝ) = t * ((m c - N * b c : ℕ) : ℝ) → X ^ (b c + s) ∣ f c) :
    False := by
  have h₀ (p) : 0 ≤ H.ν p := by
    obtain hv | ⟨c,s,hs,he⟩ := H.split p
    · exact hv
    have ht := he _ (h c s hs)
    omega
  have hs : univ.image H.marks ⊆ H.ν.support := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Finsupp.mem_support_iff.mpr (lt_of_lt_of_le zero_lt_one (H.zeros i)).ne'
  have hz : (Contact.marks u : ℤ) ≤ ∑ p ∈ H.ν.support, H.ν p := calc
    _ = ∑ _ : Fin (Contact.marks u), (1:ℤ) := by simp
    _ ≤ ∑ i, H.ν (H.marks i) := sum_le_sum fun i _ => H.zeros i
    _ = ∑ p ∈ univ.image H.marks, H.ν p := (sum_image H.marks.injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => h₀ p
  exact (below u).not_ge (le_trans (by exact_mod_cast hz) H.bound)

end Line

abbrev Marks (r n : ℕ) (μ : ℝ) := Fin r × Fin n × Fin (marks μ)

/-- Each index represents one retained point on one copy. The functions
are the projected displacements multiplied by the indicated pole power.
Ordinary mark equations are charged before choosing any kernel basis. -/
structure Jets (k : Type) [Field k] (D : Index → Type) (r N : ℕ)
    (n : Index → ℕ) (θ μ : Index → ℝ) where
  C : Type
  [finite : Fintype C]
  m : C → ℕ
  b : C → ℕ
  live : ∀ c, N*b c < m c
  raw : ∀ _ : C, ∀ i, (D i → k) →ₗ[k] PowerSeries k
  mark : ∀ i, (D i → k) →ₗ[k] (Marks r (n i) (μ i) → k)
  line : ∀ i x, x ≠ 0 → mark i x = 0 →
    Nonempty (Line m b N (θ i) (μ i) (fun c => raw c i x))

attribute [instance] Jets.finite

namespace Jets

variable (J : Jets k D r N n θ μ) (l : J.C → ℕ)

abbrev Cost (i) := Marks r (n i) (μ i) ⊕ Σ c, Fin (J.b c + l c)

def conditions (i) : (D i → k) →ₗ[k] (J.Cost l i → k) :=
  LinearMap.pi (Sum.elim (fun t => (LinearMap.proj t).comp (J.mark i))
    (fun a => (coeff a.2.val).comp (J.raw a.1 i)))

omit [∀ i, Fintype (D i)] in
theorem fixed {i x} (h : J.conditions l i x = 0) : J.mark i x = 0 :=
  funext fun a => congrFun h (.inl a)

omit [∀ i, Fintype (D i)] in
theorem early {i x} (h : J.conditions l i x = 0) (c a) (ha : a < J.b c + l c) :
    coeff a (J.raw c i x) = 0 :=
  congrFun h (.inr ⟨c,⟨a,ha⟩⟩)

def table (c : J.C) (i : Index) (a : ℕ) :=
  ((coeff (J.b c + a)).comp (J.raw c i)).comp (Kernel.pack (J.conditions l i))

theorem rank (hθ : ∀ i, 0 ≤ θ i) (i) (x)
    (hx : ∀ c a, l c ≤ a → (a:ℝ) < θ i * J.m c → J.table l c i a x = 0) : x = 0 := by
  let u := J.conditions l i
  have hh : u (Kernel.pack u x) = 0 := Kernel.range _ _
  by_contra hn
  have hz : Kernel.pack u x ≠ 0 := (map_ne_zero_iff _ (Kernel.inj _)).mpr hn
  obtain ⟨H⟩ := J.line i _ hz (J.fixed l hh)
  apply H.obstruction
  intro c s hs
  rw [X_pow_dvd_iff]
  intro a ha
  by_cases he : a < J.b c + l c
  · exact J.early l hh _ _ he
  have h₁ : ((a-J.b c : ℕ):ℝ) < s := Nat.cast_lt.mpr (by omega)
  have h₂ : (s:ℝ) ≤ θ i * J.m c := by
    rw [hs]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) (hθ i)
  have ht := hx c (a-J.b c) (by omega) (h₁.trans_le h₂)
  change coeff (J.b c + (a-J.b c)) (J.raw c i (Kernel.pack u x)) = 0 at ht
  rw [Nat.add_sub_cancel' (by omega)] at ht
  exact ht

end Jets

end BeyondBox.PlaneDeformation
