module

public import MatroidCompatibility.Bases
public import MatroidCompatibility.Boundary

/-!
From all mixed ranks to independent local lists.

The abstract local realization spaces are indexed by the two classes. Their
elements are admissible choices of one whole frame on a side. There may be
no admissible choice for some classes. The test only reads the traces at
one equal-level pair, even though compatibility asks for every mixed rank.
-/

@[expose] public section

namespace MatroidCompatibility.Combined

open Bases

abbrev Level (d : Cut) := {i : Nat // 0 < i ∧ i < d.k}
abbrev Rows (d : Cut) (i : Level d) := {a : d.Left // RowAt d i.val a}
abbrev Cols (d : Cut) (i : Level d) := {c : d.Right // ColAt d i.val c}

/-- The reference and all pairs of local choices share one cut and one
intersection score. On interior pairs their pairing ranks come from the
indicated two traces. No compatibility or basis preservation is assumed. -/
structure System (d : Cut) where
  ref : Model d
  score : d.Left → d.Right → d.Left → d.Right → Nat
  ref_recovery : Recovered ref score
  X : Type
  Y : Type
  F : X → Type
  G : Y → Type
  candidate : {x : X} → {y : Y} → F x → G y → Model d
  recovery : ∀ {x : X} {y : Y} (f : F x) (g : G y), Recovered (candidate f g) score
  P : Level d → Type
  Q : Level d → Type
  leftTrace : {x : X} → F x → (i : Level d) → Rows d i → P i
  rightTrace : {y : Y} → G y → (i : Level d) → Cols d i → Q i
  pairing : (i : Level d) → P i → Q i → Nat
  evaluation : ∀ {x : X} {y : Y} (f : F x) (g : G y)
      (i : Level d) (a : Rows d i) (c : Cols d i),
    (candidate f g).e a.val c.val = pairing i (leftTrace f i a) (rightTrace g i c)

variable {d : Cut} (s : System d)

/-- Agreement with all reference ranks, including ranks off the tested levels. -/
def Compatible (x : s.X) (y : s.Y) : Prop :=
  ∃ (f : s.F x) (g : s.G y), ∀ a c, s.ref.rank a c = (s.candidate f g).rank a c

/-- On equal-level indices the reference table is the basis indicator by
Bases.basis_at_iff. Each side supplies only its own family of traces. -/
def problem : Boundary.Problem where
  Level := Level d
  Row := Rows d
  Col := Cols d
  P := s.P
  Q := s.Q
  table := fun i a c => decide (s.ref.e a.val c.val = i.val)
  test := fun i p q => decide (s.pairing i p q = i.val)
  X := s.X
  Y := s.Y
  left := fun x t => ∃ f : s.F x, t = s.leftTrace f
  right := fun y t => ∃ g : s.G y, t = s.rightTrace g

theorem interior_iff_matches {x : s.X} {y : s.Y} (f : s.F x) (g : s.G y) :
    Interior s.ref (s.candidate f g) ↔
      Boundary.Matches (problem s) (s.leftTrace f) (s.rightTrace g) := by
  constructor
  · intro h i a c
    change decide (s.pairing i (s.leftTrace f i a) (s.rightTrace g i c) = i.val) =
      decide (s.ref.e a.val c.val = i.val)
    rw [decide_eq_decide, ← s.evaluation f g i a c]
    exact (h i.val i.property.1 i.property.2 a.val c.val a.property c.property).symm.trans
      (basis_at_iff s.ref a.property c.property)
  · intro h i hi hk a c ha hc
    let j : Level d := ⟨i, hi, hk⟩
    let u : Rows d j := ⟨a, ha⟩
    let v : Cols d j := ⟨c, hc⟩
    have hm : decide (s.pairing j (s.leftTrace f j u) (s.rightTrace g j v) = i) =
        decide (s.ref.e a c = i) := h j u v
    rw [decide_eq_decide, ← s.evaluation f g j u v] at hm
    exact (basis_at_iff s.ref ha hc).trans hm.symm

theorem compatible_iff_joint (x : s.X) (y : s.Y) :
    Compatible s x y ↔ Boundary.Joint (problem s) x y := by
  constructor
  · intro h
    obtain ⟨f, g, hall⟩ := h
    have hi := (rank_iff s.ref (s.candidate f g) s.score s.ref_recovery
      (s.recovery f g)).mp hall
    exact ⟨s.leftTrace f, s.rightTrace g, ⟨f, rfl⟩, ⟨g, rfl⟩,
      (interior_iff_matches s f g).mp hi⟩
  · intro h
    obtain ⟨u, v, ⟨f, hu⟩, ⟨g, hv⟩, hm⟩ := h
    subst u
    subst v
    have hi := (interior_iff_matches s f g).mpr hm
    exact ⟨f, g, (rank_iff s.ref (s.candidate f g) s.score s.ref_recovery
      (s.recovery f g)).mpr hi⟩

/-- The rank compatibility relation is a union of independently defined
rectangles indexed by colorings of the left trace spaces. -/
theorem rank_factorization_iff (x : s.X) (y : s.Y) :
    Compatible s x y ↔ ∃ w : Boundary.Certificate (problem s),
      Boundary.LeftAccepts (problem s) x w ∧ Boundary.RightAccepts (problem s) y w :=
  (compatible_iff_joint s x y).trans (Boundary.factorization_iff (problem s) x y)

/-- Free combination for the full rank relation is exactly cross-intersection
of the nonempty profiles after removing unused certificates. -/
theorem free_combination_iff :
    (∀ x y, (∃ b, Compatible s x b) → (∃ a, Compatible s a y) → Compatible s x y) ↔
      ∀ (x : s.X) (y : s.Y),
        (∃ w, Boundary.RetainedLeft (problem s) x w) →
        (∃ w, Boundary.RetainedRight (problem s) y w) →
        ∃ w, Boundary.RetainedLeft (problem s) x w ∧ Boundary.RetainedRight (problem s) y w := by
  simp only [compatible_iff_joint]
  exact Boundary.rectangular_iff (problem s)

end MatroidCompatibility.Combined
