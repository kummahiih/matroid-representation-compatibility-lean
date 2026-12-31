module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Möbius coefficients for the local exposure formula.

Each coefficient equals the target value minus the sum of all strictly
lower coefficients. Finiteness of the poset makes this recursion well founded.
-/

public section

namespace MatroidCompatibility.Exposure

open Finset
open scoped Classical

variable {A : Type} [Fintype A] [PartialOrder A]

/-- Separate the top term in the sum below a given point. -/
theorem sum_below (c : A → ℤ) (P : A) :
    (∑ E, if E ≤ P then c E else 0) = c P + ∑ E, if E < P then c E else 0 := by
  rw [← add_sum_erase univ (fun E => if E ≤ P then c E else 0) (mem_univ P),
    ← add_sum_erase univ (fun E => if E < P then c E else 0) (mem_univ P)]
  simp only [le_refl, ite_true, lt_self_iff_false, ite_false, zero_add]
  apply congrArg (c P + ·)
  apply sum_congr rfl
  intro E hE
  have hne := (mem_erase.mp hE).1
  rw [show E < P ↔ E ≤ P from ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩]

/-- Every integer function on a finite poset has a unique expansion in the
indicators of principal upper sets. -/
theorem coefficients_exist_unique (f : A → ℤ) :
    ∃! c : A → ℤ, ∀ P, f P = ∑ E, if E ≤ P then c E else 0 := by
  let step : (P : A) → ((E : A) → E < P → ℤ) → ℤ :=
    fun P prev => f P - ∑ E, if h : E < P then prev E h else 0
  let c : A → ℤ := wellFounded_lt.fix (C := fun _ : A => ℤ) step
  have hc : ∀ P, f P = ∑ E, if E ≤ P then c E else 0 := by
    intro P
    have eq : c P = f P - ∑ E, if E < P then c E else 0 := by
      simpa only [step, dite_eq_ite] using
        (wellFounded_lt.fix_eq (C := fun _ : A => ℤ) step P)
    rw [sum_below, eq, sub_add_cancel]
  refine ⟨c, hc, ?_⟩
  intro b hb
  funext P
  induction P using (wellFounded_lt (α := A)).induction with
  | h P ih =>
    have eq := (hb P).symm.trans (hc P)
    rw [sum_below, sum_below] at eq
    have rest : (∑ E, if E < P then b E else 0) = ∑ E, if E < P then c E else 0 := by
      apply sum_congr rfl
      intro E _
      by_cases h : E < P
      · rw [ih E h]
      · simp only [h, ite_false]
    rw [rest] at eq
    exact add_right_cancel eq

/-- All flat lists have simultaneous coefficients of the form required by
the one-sided exposure count. No restrictions on the lists are imposed. -/
theorem indicator_coefficients {I : Type} (allowed : I → A → Prop) :
    ∃ c : I → A → ℤ, ∀ i P, (if allowed i P then (1 : ℤ) else 0) =
      ∑ E, if E ≤ P then c i E else 0 := by
  exact Classical.axiomOfChoice (fun i =>
    (coefficients_exist_unique (fun P => if allowed i P then (1 : ℤ) else 0)).exists)

end MatroidCompatibility.Exposure
