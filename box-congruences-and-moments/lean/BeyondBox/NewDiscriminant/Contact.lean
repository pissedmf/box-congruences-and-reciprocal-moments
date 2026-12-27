module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod

/-!
# Uniform separation by complete rounds of pair blowups
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.NewDiscriminant.Contact

section

open Finset

/-- Labels can include empty divisors, with order zero. This permits a single schedule
to be fixed on the model, independently of the section and the prime. -/
abbrev Orders := ℕ → ℕ

def mass (S : Finset ℕ) (a : Orders) := ∑ x ∈ S, a x

def crossing (S : Finset ℕ) (a : Orders) :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ 0 < a i ∧ 0 < a j

/-- The two strict transforms and the new exceptional component in a coordinate chart. -/
def blow (i j k : ℕ) (a : Orders) : Orders := fun x =>
  if x = k then min (a i) (a j)
  else if x = i ∨ x = j then a x - min (a i) (a j) else a x

/-- Finite compositions of pair blowups. -/
inductive Route : Finset ℕ → Finset ℕ → (Orders → Orders) → Prop
  | refl (S) : Route S S id
  | step {S : Finset ℕ} {i j k : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (hk : k ∉ S) :
      Route S (insert k S) (blow i j k)
  | comp {S T U f g} : Route S T f → Route T U g → Route S U (g ∘ f)

variable {S : Finset ℕ} {i j k : ℕ}

theorem mass_blow (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (hk : k ∉ S) (a : Orders) :
    mass (insert k S) (blow i j k a) + min (a i) (a j) = mass S a := by
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have ho : (∑ x ∈ (S.erase i).erase j, blow i j k a x) =
      ∑ x ∈ (S.erase i).erase j, a x := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxj,hxi,hxs⟩ := show x ≠ j ∧ x ≠ i ∧ x ∈ S by simpa using hx
    have hxk : x ≠ k := by rintro rfl; contradiction
    simp [blow,hxk,hxi,hxj]
  have hik : i ≠ k := by rintro rfl; contradiction
  have hjk : j ≠ k := by rintro rfl; contradiction
  unfold mass
  rw [sum_insert hk, ← add_sum_erase S _ hi, ← add_sum_erase (S.erase i) _ hj', ho,
      ← add_sum_erase S _ hi, ← add_sum_erase (S.erase i) _ hj']
  simp [blow,hik,hjk]
  omega

theorem idle (hk : k ∉ S) (a : Orders) (h : min (a i) (a j) = 0) :
    (∀ x ∈ S, blow i j k a x = a x) ∧
      (crossing (insert k S) (blow i j k a) → crossing S a) := by
  have same (x : ℕ) (hx : x ∈ S) : blow i j k a x = a x := by
    have hxk : x ≠ k := by rintro rfl; contradiction
    simp [blow,h,hxk]
  have orig (x : ℕ) (hx : x ∈ insert k S) (hp : 0 < blow i j k a x) : x ∈ S := by
    rcases mem_insert.mp hx with rfl | h'
    · simp [blow,h] at hp
    exact h'
  refine ⟨same,?_⟩
  rintro ⟨u,hu,v,hv,huv,h₁,h₂⟩
  have mu := orig u hu h₁
  have mv := orig v hv h₂
  exact ⟨u,mu,v,mv,huv,(same u mu) ▸ h₁,(same v mv) ▸ h₂⟩

end

section

open Finset

theorem Route.reflects {S T f} (h : Route S T f) {a : Orders}
    (hc : crossing T (f a)) : crossing S a := by
  induction h generalizing a with
  | refl => exact hc
  | @step S i j k hi hj hne hk =>
    by_cases hm : min (a i) (a j) = 0
    · exact (idle hk a hm).2 hc
    exact ⟨i,hi,j,hj,hne,by omega,by omega⟩
  | comp _ _ ih₁ ih₂ => exact ih₁ (ih₂ hc)

/-- Each prescribed pair in the old boundary is visited. If total contact
does not drop, all of these pairs were disjoint at the original section. -/
theorem sweep (A : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (ha : ∀ p ∈ A, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2) :
    ∃ T f, Route S T f ∧ ∀ a,
      (crossing T (f a) → crossing S a) ∧
      (mass T (f a) < mass S a ∨
        mass T (f a) = mass S a ∧ ∀ p ∈ A, min (a p.1) (a p.2) = 0) := by
  induction A using Finset.induction_on generalizing S with
  | empty => exact ⟨S,id,.refl _,fun _ => ⟨id,Or.inr ⟨rfl,by simp⟩⟩⟩
  | @insert p A _ ih =>
    obtain ⟨hi,hj,hne⟩ := ha p (mem_insert_self p A)
    let k := S.sup id + 1
    have hk : k ∉ S := by
      intro h
      have : k ≤ S.sup id := le_sup (f := id) h
      exact (Nat.not_succ_le_self _) this
    have hold : ∀ q ∈ A, q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2 :=
      fun q h => ha q (mem_insert_of_mem h)
    obtain ⟨T,f,hf,hs⟩ := ih (insert k S) (by
      intro q hq
      obtain ⟨h₁,h₂,h₃⟩ := hold q hq
      exact ⟨mem_insert_of_mem h₁,mem_insert_of_mem h₂,h₃⟩)
    refine ⟨T,_,.comp (.step hi hj hne hk) hf,fun a => ?_⟩
    obtain ⟨hcross,hm⟩ := hs (blow p.1 p.2 k a)
    have hmass := mass_blow hi hj hne hk a
    simp only [Function.comp_apply]
    by_cases h : min (a p.1) (a p.2) = 0
    · obtain ⟨same,hback⟩ := idle hk a h
      refine ⟨hback ∘ hcross,?_⟩
      rcases hm with hd | ⟨he,hprev⟩
      · exact Or.inl (by omega)
      refine Or.inr ⟨by omega,?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact h
      have ho := hprev q hq
      rwa [same _ (hold q hq).1, same _ (hold q hq).2.1] at ho
    · refine ⟨fun _ => ⟨p.1,hi,p.2,hj,hne,by omega,by omega⟩,Or.inl ?_⟩
      rcases hm with hd | ⟨he,_⟩ <;> omega

theorem round (S : Finset ℕ) :
    ∃ T f, Route S T f ∧ ∀ a, crossing T (f a) →
      crossing S a ∧ mass T (f a) < mass S a := by
  let A := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  obtain ⟨T,f,hf,h⟩ := sweep A S (by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp h₁).1,(mem_product.mp h₁).2,h₂⟩)
  refine ⟨T,f,hf,fun a ha => ⟨(h a).1 ha,?_⟩⟩
  rcases (h a).2 with hd | ⟨_,he⟩
  · exact hd
  obtain ⟨i,hi,j,hj,hn,h₁,h₂⟩ := (h a).1 ha
  exact False.elim ((lt_min h₁ h₂).ne' (he (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hn⟩)))

/-- The schedule is independent of all specialisations. -/
theorem separate (S : Finset ℕ) (M : ℕ) :
    ∃ T f, Route S T f ∧ ∀ a, mass S a ≤ M → ¬ crossing T (f a) := by
  induction M generalizing S with
  | zero =>
    refine ⟨S,id,.refl _,fun a ha => ?_⟩
    rintro ⟨i,hi,_,_,_,h,_⟩
    have ht : a i ≤ mass S a := by
      unfold mass
      rw [← add_sum_erase S a hi]
      exact Nat.le_add_right _ _
    exact h.not_ge (ht.trans ha)
  | succ M ih =>
    obtain ⟨T,f,hf,ht⟩ := round S
    obtain ⟨U,g,hg,hu⟩ := ih T
    refine ⟨U,_,.comp hf hg,?_⟩
    intro a ha hc
    /- A later sweep cannot create a crossing from a single component. -/
    exact hu (f a) (by
      have := (ht a (hg.reflects hc)).2
      omega) hc

end

end BeyondBox.NewDiscriminant.Contact
