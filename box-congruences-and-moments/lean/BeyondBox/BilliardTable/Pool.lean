module

public import BeyondBox.BilliardTable.Orbit

/-!
# Factorial cancellation and coprime reciprocal mass
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

open Buckets

variable {m : ℕ} {T : ℝ} (D : Buckets (Fin m)) (n : Counts m)

def massFactor := D.factor n / (Fintype.card (Orders n) : ℝ)

def source (S : Finset ℕ) := univ.filter fun v : D.Sample n =>
  Function.Injective (D.picked n v) ∧ D.output n v ∈ S

theorem massFactor_pos : 0 < massFactor D n :=
  div_pos (D.positive n) (by positivity)

theorem reciprocal_exact {S : Finset ℕ} (hs : ∀ a ∈ S, D.represented n a) :
    mass S = massFactor D n * ∑ v ∈ source D n S, (D.model n).law.w v := by
  have hm : ∀ v ∈ source D n S, D.output n v ∈ S :=
    fun v hv => (mem_filter.mp hv).2.2
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have he : ((source D n S).filter fun v => D.output n v = a) =
      univ.filter fun v : D.Sample n => Function.Injective (D.picked n v) ∧ D.output n v = a := by
    ext v
    simp only [source, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1, h.2.symm ▸ ha⟩,h.2⟩⟩
  rw [he]
  let f := univ.filter fun v : D.Sample n => Function.Injective (D.picked n v) ∧ D.output n v = a
  have hf (v) (hv : v ∈ f) : (D.model n).law.w v = (a:ℝ)⁻¹ / D.factor n := by
    rw [D.probability, (mem_filter.mp hv).2.2]
  rw [sum_congr rfl hf, sum_const, nsmul_eq_mul]
  have hc : f.card = Fintype.card (Orders n) := fibre_card D n (hs _ ha)
  rw [hc, massFactor]
  have hp := D.positive n
  have hq : 0 < (Fintype.card (Orders n) : ℝ) := by positivity
  field_simp

theorem reciprocal_upper {S : Finset ℕ} (hs : ∀ a ∈ S, D.represented n a) :
    mass S ≤ massFactor D n := by
  rw [reciprocal_exact D n hs]
  apply mul_le_of_le_one_right (massFactor_pos D n).le
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
    (D.model n).law.nonneg v).trans_eq (D.model n).law.total

theorem reciprocal_lower {C : ℝ} {F : Finset ℕ}
    (h : 1 / 2 ≤ ∑ w ∈ retained D n F C, (D.model n).law.w w) :
    massFactor D n * (1/2) ≤ mass ((retained D n F C).image (D.output n)) := by
  let S := (retained D n F C).image (D.output n)
  have hs : ∀ a ∈ S, D.represented n a := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    exact ⟨w, (mem_filter.mp hw).2.1.1, rfl⟩
  rw [reciprocal_exact D n hs]
  apply mul_le_mul_of_nonneg_left _ (massFactor_pos D n).le
  have hsub : retained D n F C ⊆ source D n S :=
    fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1.1,
      mem_image_of_mem (D.output n) hw⟩
  exact h.trans (sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => (D.model n).law.nonneg v)

theorem massFactor_eq :
    massFactor D n = weight n * (exp 1)^m * D.factor n := by
  rw [massFactor, number, Nat.cast_prod, weight_exact, ← exp_natCast_mul, mul_one, exp_neg]
  have hp := exp_pos (m:ℝ)
  field_simp

def growth (m : ℕ) := (exp 1 * log 2)^m

theorem massFactor_bounds (mt : Mertens) (hT : Wide T) (hn : Above n) :
    let D := bins mt hT.large m
    exp (-1) * growth m * weight n ≤ massFactor D n ∧
    massFactor D n ≤ exp 1 * growth m * (1 / log 2)^height n m * weight n := by
  let D := bins mt hT.large m
  obtain ⟨hl,hu⟩ := factor_bounds mt hT hn
  have hp : 0 < log 2 := by positivity
  have hs : m = used n m + height n m := (Nat.add_sub_of_le (hn m le_rfl)).symm
  have he : (log 2)^m * (1/log 2)^height n m = (log 2)^used n m := by
    calc
      _ = (log 2)^(used n m + height n m) * (1/log 2)^height n m := by rw [← hs]
      _ = _ := by rw [pow_add, one_div_pow]; field_simp
  have hw := weight_pos n
  change _ ≤ massFactor D n ∧ massFactor D n ≤ _
  rw [massFactor_eq, growth, mul_pow]
  constructor
  · have hh := pow_le_pow_of_le_one hp.le (by linarith [log_two_lt_d9]) (hn m le_rfl)
    have hx := (mul_le_mul_of_nonneg_left hh (exp_pos (-1)).le).trans hl
    linarith only [mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ weight n * exp 1 ^ m)]
  have hx := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ weight n * exp 1 ^ m)
  rw [← he] at hx
  linarith only [hx]

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m : ℕ} {T C A : ℝ} {D : Buckets (Fin m)} {n : Counts m}

def Class (D : Buckets (Fin m)) (C : ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ D.supported a ∧ Excursion C (D.counts a) ∧ Plenty (target C m) a

def pool (D : Buckets (Fin m)) (s : Finset (Counts m)) (F : Finset ℕ) (C : ℝ) :=
  s.biUnion fun n => (retained D n F C).image (D.output n)

theorem retained_counts {F : Finset ℕ} {a : ℕ}
    (ha : a ∈ (retained D n F C).image (D.output n)) : D.counts a = n := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
  exact counts_output D n (mem_filter.mp hw).2.1.1

theorem pool_class {s : Finset (Counts m)} (hs : ∀ n ∈ s, Excursion C n)
    {a : ℕ} {F : Finset ℕ} (ha : a ∈ pool D s F C) :
    Class D C a ∧ ∀ p ∈ a.primeFactors, p ∉ F := by
  obtain ⟨n,hn,ha⟩ := mem_biUnion.mp ha
  have he := retained_counts ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
  obtain ⟨_,⟨hi,hf⟩,hp⟩ := mem_filter.mp hw
  have h : Divisor.ListOf (D.picked n w) := ⟨D.prime_at n w,hi⟩
  refine ⟨⟨h.squarefree _,?_,he.symm ▸ hs _ hn,hp⟩,?_⟩
  · intro p hq
    rw [Buckets.output, h.factors] at hq
    obtain ⟨⟨j,k⟩,_,rfl⟩ := mem_image.mp hq
    exact ⟨j, (w j k).property⟩
  intro p hq
  rw [Buckets.output, h.factors] at hq
  obtain ⟨t,_,rfl⟩ := mem_image.mp hq
  exact hf t

theorem pool_lower (mt : Mertens) (hT : Wide T) (hC : 1 ≤ C)
    {s : Finset (Counts m)} (hs : ∀ n ∈ s, Excursion C n)
    {F : Finset ℕ} (hF : Sparse (bins mt hT.large m) F) :
    let D := bins mt hT.large m
    exp (-1) / 2 * growth m * ∑ n ∈ s, weight n ≤ mass (pool D s F C) := by
  let D := bins mt hT.large m
  have hd : (↑s : Set (Counts m)).PairwiseDisjoint
      (fun n => (retained D n F C).image (D.output n)) := by
    intro x _ y _ hxy
    exact disjoint_left.mpr fun a ha hb => hxy ((retained_counts ha).symm.trans (retained_counts hb))
  change _ ≤ mass (pool D s F C)
  rw [mass, pool, sum_biUnion hd, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h := hs n hn
  refine le_trans ?_ (reciprocal_lower D n (retained_mass mt hT hC h hF))
  linarith only [(massFactor_bounds n mt hT h.1.1).1]

theorem pool_coprime {s : Finset (Counts m)} (hs : ∀ n ∈ s, Excursion C n)
    {a : ℕ} (ha : a ∈ pool D s ∅ C) :
    pool D s a.primeFactors C ⊆ (pool D s ∅ C).filter fun b => a.Coprime b := by
  intro b hb
  obtain ⟨⟨hsq,_⟩,hF⟩ := pool_class hs hb
  refine mem_filter.mpr ⟨?_, Nat.coprime_of_dvd fun p hp hpa hpb =>
    hF p (Nat.mem_primeFactors.mpr ⟨hp,hpb,hsq.ne_zero⟩)
      (Nat.mem_primeFactors.mpr ⟨hp,hpa,(pool_class hs ha).1.1.ne_zero⟩)⟩
  obtain ⟨n,hn,hb⟩ := mem_biUnion.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  obtain ⟨_,⟨hi,_⟩,hp⟩ := mem_filter.mp hw
  exact mem_biUnion.mpr ⟨n,hn,mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_univ _, ⟨hi,fun _ => notMem_empty _⟩,hp⟩)⟩

theorem pairMass_eq (S : Finset ℕ) :
    pairMass S = ∑ a ∈ S, (a:ℝ)⁻¹ * mass (S.filter fun b => a.Coprime b) := by
  rw [pairMass, goodPairs, sum_filter, sum_product]
  exact sum_congr rfl fun a _ => by simp [mass, sum_filter, mul_sum]

theorem pool_pair (mt : Mertens) (hT : Wide T) (hC : 1 ≤ C)
    {s : Finset (Counts m)} (hs : ∀ n ∈ s, Excursion C n) :
    let D := bins mt hT.large m
    (exp (-1) / 2 * growth m * ∑ n ∈ s, weight n)^2 ≤ pairMass (pool D s ∅ C) := by
  let D := bins mt hT.large m
  have hl := pool_lower mt hT hC hs (F := ∅) (by intro j; simp)
  let M := exp (-1) / 2 * growth m * ∑ n ∈ s, weight n
  have hm : 0 ≤ M := by
    have h := sum_nonneg (s := s) (fun n _ => (weight_pos n).le)
    unfold M growth
    positivity
  change M^2 ≤ pairMass (pool D s ∅ C)
  rw [sq, pairMass_eq]
  refine (mul_le_mul_of_nonneg_right hl hm).trans ?_
  rw [mass, sum_mul]
  refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hf : Sparse D a.primeFactors := (pool_class hs ha).1.2.2.1.1.1.few
  exact (pool_lower mt hT hC hs hf).trans (mass_mono (pool_coprime hs ha))

end BeyondBox.BilliardTable
