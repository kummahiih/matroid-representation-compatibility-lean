module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
One-sided exposure counts. A list is a predicate on the possible inverse
images of a flat. Impose injectivity by requiring the inverse image of the
zero flat to be zero. All sums use integers, even in positive characteristic.
-/

@[expose] public section
namespace MatroidCompatibility.Exposure

open Finset Module
open scoped Classical
noncomputable section

/-- An arbitrary family of incidence tests admits a product-of-sums expansion. -/
theorem incidence_count {I A H : Type} [Fintype I] [Fintype A] [Fintype H]
    (good : I → H → Prop) (inc : I → H → A → Prop) (c : I → A → ℤ)
    (expand : ∀ i h, (if good i h then (1 : ℤ) else 0) =
      ∑ a, if inc i h a then c i a else 0) :
    (∑ h, if ∀ i, good i h then (1 : ℤ) else 0) =
      ∑ d : I → A, (∏ i, c i (d i)) * ∑ h, if ∀ i, inc i h (d i) then (1 : ℤ) else 0 := by
  calc
    _ = ∑ h, ∏ i, ∑ a, if inc i h a then c i a else 0 := by
      apply sum_congr rfl
      intro h _
      simp_rw [← expand]
      exact Fintype.prod_boole.symm
    _ = ∑ h, ∑ d : I → A, ∏ i, if inc i h (d i) then c i (d i) else 0 := by
      apply sum_congr rfl
      intro h _
      exact Fintype.prod_sum (κ := fun _ => A) (fun i a => if inc i h a then c i a else 0)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro h _
      rw [Fintype.prod_ite_zero]
      simp only [mul_ite, mul_one, mul_zero]

variable {K D V I : Type} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup V] [Module K V]

/-- Linear solution space of all the required containments. -/
def solutions (U : I → Submodule K V) (d : I → Submodule K D) :
    Submodule K (D →ₗ[K] V) where
  carrier := {h | ∀ i, d i ≤ (U i).comap h}
  zero_mem' := by
    intro i x _
    exact (U i).zero_mem
  add_mem' := by
    intro f g hf hg i x hx
    exact (U i).add_mem (hf i hx) (hg i hx)
  smul_mem' := by
    intro a f hf i x hx
    exact (U i).smul_mem a (hf i hx)

variable [Fintype K]
  [Fintype I] [Fintype (D →ₗ[K] V)] [Fintype (Submodule K D)]

/-- Rank evaluation of the exposure count, with coefficients specified by
their cumulative sums. Each exponent is the nullity of an explicit system. -/
theorem exposure_count (U : I → Submodule K V) (allowed : I → Submodule K D → Prop)
    (c : I → Submodule K D → ℤ)
    (hc : ∀ i P, (if allowed i P then (1 : ℤ) else 0) =
      ∑ E, if E ≤ P then c i E else 0) :
    (∑ h : D →ₗ[K] V, if ∀ i, allowed i ((U i).comap h) then (1 : ℤ) else 0) =
      ∑ d : I → Submodule K D, (∏ i, c i (d i)) *
        (Fintype.card K : ℤ) ^ finrank K (solutions U d) := by
  rw [incidence_count (fun i (h : D →ₗ[K] V) => allowed i ((U i).comap h))
    (fun i h E => E ≤ (U i).comap h) c (fun i h => hc i _)]
  apply sum_congr rfl
  intro d _
  congr 1
  let L := solutions U d
  let _ : Fintype L := Fintype.ofFinite L
  rw [Finset.sum_boole, ← Fintype.card_subtype (fun h => ∀ i, d i ≤ (U i).comap h)]
  have hcard : Fintype.card { h : D →ₗ[K] V // ∀ i, d i ≤ (U i).comap h } = Fintype.card L :=
    Fintype.card_congr (Equiv.refl _)
  rw [hcard]
  rw [Module.card_eq_pow_finrank (K := K), Int.natCast_pow]

end
end MatroidCompatibility.Exposure
