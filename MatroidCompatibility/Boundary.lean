module

public import Std

/-!
The combinatorial part of the compatibility argument.

A local exposure supplies one family of traces across *all* levels. The
predicates on these families can include arbitrary restrictions within a side.
For the application, the input to this module is the equal-level basis test.
No claim about which families come from vector spaces is needed here.
-/

@[expose] public section

namespace MatroidCompatibility.Boundary

/-- Level-indexed tables, trace tests and families of admissible traces. -/
structure Problem where
  Level : Type
  Row : Level → Type
  Col : Level → Type
  P : Level → Type
  Q : Level → Type
  table : (i : Level) → Row i → Col i → Bool
  test : (i : Level) → P i → Q i → Bool
  X : Type
  Y : Type
  left : X → ((i : Level) → Row i → P i) → Prop
  right : Y → ((i : Level) → Col i → Q i) → Prop

variable (d : Problem)

abbrev LeftTraces := (i : d.Level) → d.Row i → d.P i
abbrev RightTraces := (i : d.Level) → d.Col i → d.Q i

def Matches (f : LeftTraces d) (g : RightTraces d) : Prop :=
  ∀ i a c, d.test i (f i a) (g i c) = d.table i a c

def Joint (x : d.X) (y : d.Y) : Prop :=
  ∃ (f : LeftTraces d) (g : RightTraces d), d.left x f ∧ d.right y g ∧ Matches d f g

/-- Equal rows have literally the same color. Only occurring rows are colors. -/
abbrev Color (i : d.Level) := {u : d.Col i → Bool // ∃ a : d.Row i, d.table i a = u}

def rowColor (i : d.Level) (a : d.Row i) : Color d i :=
  ⟨d.table i a, a, rfl⟩

/-- The extra color none means unused. -/
abbrev Certificate := (i : d.Level) → d.P i → Option (Color d i)

def LeftAccepts (x : d.X) (w : Certificate d) : Prop :=
  ∃ f : LeftTraces d, d.left x f ∧ ∀ i a, w i (f i a) = some (rowColor d i a)

def RightAccepts (y : d.Y) (w : Certificate d) : Prop :=
  ∃ g : RightTraces d, d.right y g ∧
    ∀ i c p (u : Color d i), w i p = some u → d.test i p (g i c) = u.val c

/-- Equal occupied traces yield equal table rows, with no converse assumed. -/
theorem row_congruence {f : LeftTraces d} {g : RightTraces d} (h : Matches d f g)
    (i : d.Level) (a b : d.Row i) (e : f i a = f i b) :
    d.table i a = d.table i b := by
  funext c
  calc
    d.table i a c = d.test i (f i a) (g i c) := (h i a c).symm
    _ = d.test i (f i b) (g i c) := congrArg (fun p => d.test i p (g i c)) e
    _ = d.table i b c := h i b c

/-- Select a representative for each nonempty fiber of the left trace map. -/
noncomputable def occupied (f : LeftTraces d) : Certificate d := by
  classical
  exact fun i p =>
    if h : ∃ a, f i a = p then some (rowColor d i (Classical.choose h)) else none

theorem occupied_at {f : LeftTraces d} {g : RightTraces d} (h : Matches d f g)
    (i : d.Level) (a : d.Row i) :
    occupied d f i (f i a) = some (rowColor d i a) := by
  have ha : ∃ b, f i b = f i a := ⟨a, rfl⟩
  unfold occupied
  rw [dite_eq_left ha]
  apply congrArg some
  apply Subtype.ext
  exact row_congruence d h i (Classical.choose ha) a (Classical.choose_spec ha)

theorem occupied_source (f : LeftTraces d) (i : d.Level) (p : d.P i) (u : Color d i)
    (hu : occupied d f i p = some u) :
    ∃ a, f i a = p ∧ rowColor d i a = u := by
  unfold occupied at hu
  by_cases hp : ∃ a, f i a = p
  · rw [dite_eq_left hp] at hu
    exact ⟨Classical.choose hp, Classical.choose_spec hp, Option.some.inj hu⟩
  · rw [dite_eq_right hp] at hu
    cases hu

/-- The same coloring must be accepted by two independently chosen exposures. -/
theorem factorization_iff (x : d.X) (y : d.Y) :
    Joint d x y ↔ ∃ w : Certificate d, LeftAccepts d x w ∧ RightAccepts d y w := by
  constructor
  · intro h
    obtain ⟨f, g, hf, hg, hfg⟩ := h
    refine ⟨occupied d f, ⟨f, hf, occupied_at d hfg⟩, g, hg, ?_⟩
    intro i c p u hu
    obtain ⟨a, hp, hc⟩ := occupied_source d f i p u hu
    rw [← hp, ← hc]
    exact hfg i a c
  · intro h
    obtain ⟨w, ⟨f, hf, hw⟩, ⟨g, hg, hv⟩⟩ := h
    exact ⟨f, g, hf, hg, fun i a c => hv i c (f i a) (rowColor d i a) (hw i a)⟩

/-- Delete certificates unused on the opposite side. -/
def RetainedLeft (x : d.X) (w : Certificate d) : Prop :=
  LeftAccepts d x w ∧ ∃ y, RightAccepts d y w

def RetainedRight (y : d.Y) (w : Certificate d) : Prop :=
  RightAccepts d y w ∧ ∃ x, LeftAccepts d x w

theorem left_projection_iff (x : d.X) :
    (∃ y, Joint d x y) ↔ ∃ w, RetainedLeft d x w := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h
    obtain ⟨w, hl, hr⟩ := (factorization_iff d x y).mp hy
    exact ⟨w, hl, y, hr⟩
  · intro h
    obtain ⟨w, hl, y, hr⟩ := h
    exact ⟨y, (factorization_iff d x y).mpr ⟨w, hl, hr⟩⟩

theorem right_projection_iff (y : d.Y) :
    (∃ x, Joint d x y) ↔ ∃ w, RetainedRight d y w := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h
    obtain ⟨w, hl, hr⟩ := (factorization_iff d x y).mp hx
    exact ⟨w, hr, x, hl⟩
  · intro h
    obtain ⟨w, hr, x, hl⟩ := h
    exact ⟨x, (factorization_iff d x y).mpr ⟨w, hl, hr⟩⟩

def Rectangular : Prop :=
  ∀ x y, (∃ b, Joint d x b) → (∃ a, Joint d a y) → Joint d x y

/-- Free combination iff every pair of nonempty retained profiles intersects. -/
theorem rectangular_iff :
    Rectangular d ↔
      ∀ x y, (∃ w, RetainedLeft d x w) → (∃ w, RetainedRight d y w) →
        ∃ w, RetainedLeft d x w ∧ RetainedRight d y w := by
  constructor
  · intro hall x y hx hy
    have h := hall x y ((left_projection_iff d x).mpr hx) ((right_projection_iff d y).mpr hy)
    obtain ⟨w, hl, hr⟩ := (factorization_iff d x y).mp h
    exact ⟨w, ⟨hl, y, hr⟩, hr, x, hl⟩
  · intro hall x y hx hy
    obtain ⟨w, hl, hr⟩ :=
      hall x y ((left_projection_iff d x).mp hx) ((right_projection_iff d y).mp hy)
    exact (factorization_iff d x y).mpr ⟨w, hl.1, hr.1⟩

/-- A realized row type can be encoded by a trace from any reference witness. -/
noncomputable def encodeColor (f : LeftTraces d) (i : d.Level) (u : Color d i) : d.P i :=
  f i (Classical.choose u.property)

theorem encodeColor_injective {f : LeftTraces d} {g : RightTraces d}
    (h : Matches d f g) (i : d.Level) (u v : Color d i)
    (he : encodeColor d f i u = encodeColor d f i v) : u = v := by
  apply Subtype.ext
  calc
    u.val = d.table i (Classical.choose u.property) :=
      (Classical.choose_spec u.property).symm
    _ = d.table i (Classical.choose v.property) :=
      row_congruence d h i _ _ he
    _ = v.val := Classical.choose_spec v.property

/-- An explicit injection into the product of function spaces giving the
cardinality bound. This statement does not require finite types. -/
theorem certificate_embedding (h : ∃ x y, Joint d x y) :
    ∃ enc : Certificate d → ((i : d.Level) → d.P i → Option (d.P i)),
      ∀ u v, enc u = enc v → u = v := by
  obtain ⟨_, _, f, g, _, _, hfg⟩ := h
  refine ⟨fun w i p => Option.map (encodeColor d f i) (w i p), ?_⟩
  intro u v huv
  funext i p
  have he : Option.map (encodeColor d f i) (u i p) =
      Option.map (encodeColor d f i) (v i p) := congrFun (congrFun huv i) p
  cases hu : u i p with
  | none =>
    cases hv : v i p with
    | none => rfl
    | some b =>
      rw [hu, hv] at he
      cases he
  | some a =>
    cases hv : v i p with
    | none =>
      rw [hu, hv] at he
      cases he
    | some b =>
      rw [hu, hv] at he
      apply congrArg some
      exact encodeColor_injective d hfg i a b (Option.some.inj he)

end MatroidCompatibility.Boundary

namespace MatroidCompatibility.Plane

variable {A B Link Point : Type}
variable (la : A → Option Link) (lb : B → Option Link)
variable (p : A → Point) (q : B → Point)

/-- A coincidence is required precisely for opposite labels on the same link. -/
def ExactMatches : Prop :=
  ∀ a b, p a = q b ↔ ∃ i, la a = some i ∧ lb b = some i

/-- The two sides use distinct slots for different links. The left private
set is disjoint from all slots. The right private points avoid both. -/
def Allocation : Prop :=
  ∃ (mark : Link → Point) (U : Point → Prop),
    (∀ i j, mark i = mark j → i = j) ∧
    (∀ i, ¬ U (mark i)) ∧
    (∀ a i, la a = some i → p a = mark i) ∧
    (∀ b i, lb b = some i → q b = mark i) ∧
    (∀ a, la a = none → U (p a)) ∧
    (∀ b, lb b = none → ¬ U (q b) ∧ ∀ i, q b ≠ mark i)

/-- The plane allocation criterion before quotienting by simultaneous changes
of projective frame. Each link has at least one label on each side. -/
theorem allocations_iff
    (leftHit : ∀ i, ∃ a, la a = some i)
    (rightHit : ∀ i, ∃ b, lb b = some i) :
    ExactMatches la lb p q ↔ Allocation la lb p q := by
  constructor
  · intro hm
    let l := fun i => Classical.choose (leftHit i)
    let r := fun i => Classical.choose (rightHit i)
    have hl : ∀ i, la (l i) = some i := fun i => Classical.choose_spec (leftHit i)
    have hr : ∀ i, lb (r i) = some i := fun i => Classical.choose_spec (rightHit i)
    let mark := fun i => p (l i)
    let U := fun z => ∃ a, la a = none ∧ p a = z
    have rightMark : ∀ b i, lb b = some i → q b = mark i := by
      intro b i hb
      exact ((hm (l i) b).mpr ⟨i, hl i, hb⟩).symm
    have avoid : ∀ b, ¬ U (q b) := by
      intro b h
      obtain ⟨a, ha, e⟩ := h
      obtain ⟨i, hai, _⟩ := (hm a b).mp e
      rw [ha] at hai
      cases hai
    refine ⟨mark, U, ?_, ?_, ?_, rightMark, ?_, ?_⟩
    · intro i j e
      have h : p (l i) = q (r j) := e.trans (rightMark (r j) j (hr j)).symm
      obtain ⟨k, hi, hj⟩ := (hm (l i) (r j)).mp h
      exact Option.some.inj (((hl i).symm.trans hi).trans (hj.symm.trans (hr j)))
    · intro i
      rw [← rightMark (r i) i (hr i)]
      exact avoid (r i)
    · intro a i ha
      exact ((hm a (r i)).mpr ⟨i, ha, hr i⟩).trans (rightMark (r i) i (hr i))
    · intro a ha
      exact ⟨a, ha, rfl⟩
    · intro b hb
      refine ⟨avoid b, ?_⟩
      intro i e
      obtain ⟨j, _, hj⟩ := (hm (l i) b).mp e.symm
      rw [hb] at hj
      cases hj
  · intro h
    obtain ⟨mark, U, inj, notU, pl, qr, pu, qu⟩ := h
    intro a b
    constructor
    · intro hab
      cases ha : la a with
      | none =>
        have hu : U (q b) := hab ▸ pu a ha
        cases hb : lb b with
        | none => exact False.elim ((qu b hb).1 hu)
        | some j =>
          rw [qr b j hb] at hu
          exact False.elim (notU j hu)
      | some i =>
        have hi : q b = mark i := hab.symm.trans (pl a i ha)
        cases hb : lb b with
        | none => exact False.elim ((qu b hb).2 i hi)
        | some j =>
          have he : i = j := inj i j (hi.symm.trans (qr b j hb))
          exact ⟨i, rfl, congrArg some he.symm⟩
    · intro hlink
      obtain ⟨i, ha, hb⟩ := hlink
      exact (pl a i ha).trans (qr b i hb).symm

end MatroidCompatibility.Plane
