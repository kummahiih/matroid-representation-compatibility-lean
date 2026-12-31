module

public import MatroidCompatibility.Boundary
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Factorial.Basic

/-! Counting arguments for the general interface and the sharp plane bound. -/

public section

namespace MatroidCompatibility.Boundary
open scoped Classical

variable (d : Problem) [Fintype d.Level] [∀ i, Fintype (d.P i)]

/-- Cardinal bound for the full dependent family of colors. -/
theorem certificate_bound [Fintype (Certificate d)] (h : ∃ x y, Joint d x y) :
    Fintype.card (Certificate d) ≤ ∏ i, (Fintype.card (d.P i) + 1) ^ Fintype.card (d.P i) := by
  obtain ⟨enc, he⟩ := certificate_embedding d h
  have b := Fintype.card_le_of_injective enc (fun {x y} hxy => he x y hxy)
  rw [Fintype.card_pi] at b
  simpa only [Fintype.card_fun, Fintype.card_option] using b

end MatroidCompatibility.Boundary

namespace MatroidCompatibility.Plane

/-- After fixing at least three links, the nonempty proper allocations
of the remaining n points fit in n! slots whenever n ≥ 2. -/
theorem allocation_bound (n : ℕ) (hn : 2 ≤ n) : 2 ^ n ≤ Nat.factorial n + 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    have hfact : 2 ≤ Nat.factorial n := Nat.factorial_le hn
    have hmul := Nat.mul_le_mul_right (Nat.factorial n) (show 3 ≤ n + 1 by omega)
    omega

/-- The arithmetic bound after normalizing up to two linked points, for p ≥ 7. -/
theorem few_links_bound (m : ℕ) (hm : 5 ≤ m) : 2 ^ m + 1 ≤ Nat.factorial m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ]
    have hmul := Nat.mul_le_mul_right (Nat.factorial m) (show 2 ≤ m + 1 by omega)
    omega

/-- Any rectangle cover of a diagonal relation has at least as many
rectangles as points. The converse is the singleton cover. -/
theorem diagonal_lower_bound {X Ω : Type} [Fintype X] [Fintype Ω]
    (l r : X → Ω → Prop) (h : ∀ x y, x = y ↔ ∃ w, l x w ∧ r y w) :
    Fintype.card X ≤ Fintype.card Ω := by
  let f := fun x => Classical.choose ((h x x).mp rfl)
  have hf (x : X) : l x (f x) ∧ r x (f x) := Classical.choose_spec ((h x x).mp rfl)
  apply Fintype.card_le_of_injective f
  intro x y he
  exact (h x y).mpr ⟨f y, he ▸ (hf x).1, (hf y).2⟩

end MatroidCompatibility.Plane
