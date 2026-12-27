module

public import BeyondBox.TwistRank.Fixed
public import BeyondBox.RankSlack.Main

/-!
# Transporting the exact height tests from an atlas
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial BeyondBox.TwistRank BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankAssembly


variable {E : Cubic} {r : ℕ} {pos : Bool} {K A : Type}

abbrev Charts (E : Cubic) (r : ℕ) (pos : Bool) (K A : Type) :=
  Atlas (Model E r pos) K A ℤ r

abbrev Domain (f : ℤ[X]) (n : ℕ) (pos : Bool) := Binary.Domain n f.coeff pos

def size {f : ℤ[X]} {n : ℕ} {positive : Bool} (v : Domain f n positive) : ℝ :=
  (GranvilleTwists.kernel (Binary.evaluate n f.coeff v.val)).natAbs

/-- One representative form, transported tuples indexed by model and stabilizer
label, and the geometric description of their tests outside fixed exceptions.
Both primitive signs are retained in the injection. -/
structure Packet (L : Charts E r pos K A) (c : ℝ) (s : Finset (Model E r pos)) (j : K × ℝ) where
  f : ℤ[X]
  n : ℕ
  lower : f.natDegree ≤ n
  upper : n ≤ f.natDegree + 1
  simple : (complexPoly f).Separable
  sign : pos = true → ∃ z, 0 < realForm f n z
  models : Binary.Models n f.coeff pos
  reps : Finset (Model E r pos × ℕ)
  labels : reps.image Prod.fst = L.block c s j
  genus : ∀ a : reps, n = 2 * a.val.1.shape.genus + 2
  image : Domain f n pos → A
  injective : Function.Injective image
  preserves : ∀ v, (L.chart j.1).height (image v) = Binary.H v
  outside : Finset A
  covers : ∀ X x, x ∈ L.vectors c s j X → x ∉ outside → ∃ v, image v = x
  bad : Finset (Domain f n pos)
  point : Domain f n pos → reps → Fin r → ℝ
  tests : ∀ X v, v ∉ bad → ∀ t ∈ L.block c s j,
    (image v ∈ L.test t X ↔ size v ≤ X ∧
      ∃ a : reps, a.val.1 = t ∧ ∀ i, point v a i ≤ c * Real.log X)

namespace Packet

variable {L : Charts E r pos K A} {c : ℝ} {s : Finset (Model E r pos)} {j : K × ℝ}
    (P : Packet L c s j)

abbrev V := Domain P.f P.n pos

abbrev J := (P.reps : Type)

theorem member (a : P.J) : a.val.1 ∈ L.block c s j := by
  rw [← P.labels]
  exact mem_image_of_mem _ a.property

theorem occupied (hj : j ∈ s.image (L.tag c)) : Nonempty P.J := by
  obtain ⟨t,ht,he⟩ := mem_image.mp hj
  have hm : t ∈ L.block c s j := mem_filter.mpr ⟨ht,he⟩
  rw [← P.labels] at hm
  obtain ⟨a,ha,_⟩ := mem_image.mp hm
  exact ⟨⟨a,ha⟩⟩

def accepted (X : ℝ) : Finset P.V :=
  ((L.vectors c s j X).preimage P.image P.injective.injOn).filter fun v => v ∉ P.bad

theorem mem_accepted {v : P.V} {X : ℝ} :
    v ∈ P.accepted X ↔ P.image v ∈ L.vectors c s j X ∧ v ∉ P.bad := by
  simp only [accepted, mem_filter, mem_preimage]

theorem exact_test {v : P.V} {X : ℝ} :
    v ∈ P.accepted X ↔ v ∉ P.bad ∧ size v ≤ X ∧
       ∃ a : P.J, ∀ i, P.point v a i ≤ c * Real.log X := by
  rw [P.mem_accepted]
  constructor
  · rintro ⟨hv,hb⟩
    obtain ⟨t,ht,hh⟩ := mem_biUnion.mp hv
    obtain ⟨hd,a,_,ha⟩ := (P.tests X v hb t ht).mp hh
    exact ⟨hb,hd,a,ha⟩
  · rintro ⟨hb,hd,a,ha⟩
    exact ⟨mem_biUnion.mpr ⟨a.val.1,P.member a,
      (P.tests X v hb _ (P.member a)).mpr ⟨hd,a,rfl,ha⟩⟩,hb⟩

def plan (h : Reduction P.accepted Binary.H j.2) :
    WindowPlan (L.vectors c s j) (L.chart j.1).height j.2 where
  V := P.V
  accepted := P.accepted
  H := Binary.H
  data := h
  transport := P.image
  injective := P.injective
  preserves := P.preserves
  bad := P.outside ∪ P.bad.image P.image
  agreement := Eventually.of_forall fun X x hx => by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := P.covers X x h (fun h' => hx (mem_union_left _ h'))
      refine mem_image.mpr ⟨v, P.mem_accepted.mpr ⟨hv ▸ h, ?_⟩, hv⟩
      exact fun hb => hx (mem_union_right _ (mem_image.mpr ⟨v,hb,hv⟩))
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (P.mem_accepted.mp hv).1

end Packet
end BeyondBox.RankAssembly
