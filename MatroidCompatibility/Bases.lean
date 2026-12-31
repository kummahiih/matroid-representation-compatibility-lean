module

public import Std

/-!
The equal-level basis reduction.

The two index types name subsets A of S and C of T. A pair names the ground
subset A ∪ (T \\ C). Cardinalities and ranks are natural numbers. The proof
uses only elementary rank bounds and the mixed rank formula. In particular,
it does not assume that a basis occurs only among the indicated indices.
-/

@[expose] public section

namespace MatroidCompatibility.Bases

/-- The common data of the two minors and their quotients.
The rank of the whole ground set is l + rho and the size of T is z + rho. -/
structure Cut where
  Left : Type
  Right : Type
  l : Nat
  rho : Nat
  z : Nat
  k : Nat
  sizeA : Left → Nat
  sizeC : Right → Nat
  L : Left → Nat
  Z : Right → Nat
  L₀ : Left → Nat
  Z₀ : Right → Nat
  left_size : ∀ a, L a ≤ sizeA a
  right_size : ∀ c, Z c ≤ sizeC c
  left_quotient : ∀ a, L₀ a ≤ L a
  right_quotient : ∀ c, Z₀ c ≤ Z c
  left_capacity : ∀ a, L₀ a + k ≤ l
  right_capacity : ∀ c, Z₀ c + k ≤ z
  left_loss : ∀ a, L a ≤ L₀ a + k
  right_loss : ∀ c, Z c ≤ Z₀ c + k

variable {d : Cut}

/-- A mixed rank table and its pairing ranks, with all subtractions cleared
in the mixed rank identity. The two loss terms are the trace dimensions. -/
structure Model (d : Cut) where
  rank : d.Left → d.Right → Nat
  e : d.Left → d.Right → Nat
  mixed : ∀ a c,
    rank a c + d.sizeC c + (d.L a - d.L₀ a) + (d.Z c - d.Z₀ c) =
      d.L a + d.Z c + d.rho + d.k + e a c
  left_bound : ∀ a c, e a c ≤ d.L a - d.L₀ a
  right_bound : ∀ a c, e a c ≤ d.Z c - d.Z₀ c
  lower_bound : ∀ a c, (d.L a - d.L₀ a) + (d.Z c - d.Z₀ c) ≤ d.k + e a c

/-- Independence in L, spanning in its quotient, and the level condition. -/
def RowAt (d : Cut) (i : Nat) (a : d.Left) : Prop :=
  d.L a = d.sizeA a ∧ d.L₀ a + d.k = d.l ∧ d.sizeA a + d.k = d.l + i

/-- Independence in Z, spanning in its quotient, and the level condition. -/
def ColAt (d : Cut) (i : Nat) (c : d.Right) : Prop :=
  d.Z c = d.sizeC c ∧ d.Z₀ c + d.k = d.z ∧ d.sizeC c + d.k = d.z + i

/-- Full rank and ground subset size equal to the full rank.
The second equality cancels rho from sizeA + z + rho = sizeC + l + rho. -/
def IsBasis (m : Model d) (a : d.Left) (c : d.Right) : Prop :=
  m.rank a c = d.l + d.rho ∧ d.sizeA a + d.z = d.sizeC c + d.l

theorem row_loss {i : Nat} {a : d.Left} (ha : RowAt d i a) :
    d.L a - d.L₀ a = i := by
  obtain ⟨_, _, _⟩ := ha
  omega

theorem col_loss {i : Nat} {c : d.Right} (hc : ColAt d i c) :
    d.Z c - d.Z₀ c = i := by
  obtain ⟨_, _, _⟩ := hc
  omega

/-- Full rank forces both quotient spanning conditions and both independence
conditions once the ground subset has the prescribed size. -/
theorem basis_iff (m : Model d) (a : d.Left) (c : d.Right) :
    IsBasis m a c ↔
      ∃ i, i ≤ d.k ∧ RowAt d i a ∧ ColAt d i c ∧ m.e a c = i := by
  have hm := m.mixed a c
  have hla := d.left_quotient a
  have hzc := d.right_quotient c
  constructor
  · intro hb
    obtain ⟨hr, hsize⟩ := hb
    have hl := d.left_size a
    have hz := d.right_size c
    have hcapL := d.left_capacity a
    have hcapZ := d.right_capacity c
    have hleft := m.left_bound a c
    have hright := m.right_bound a c
    have hloss := d.left_loss a
    refine ⟨m.e a c, ?_, ?_, ?_, rfl⟩
    · omega
    · unfold RowAt
      omega
    · unfold ColAt
      omega
  · intro h
    obtain ⟨i, _, ⟨ha, ha₀, hai⟩, ⟨hc, hc₀, hci⟩, he⟩ := h
    unfold IsBasis
    omega

/-- On an equal-level pair, the full rank deficit is i minus the pairing rank. -/
theorem level_rank (m : Model d) {i : Nat} {a : d.Left} {c : d.Right}
    (ha : RowAt d i a) (hc : ColAt d i c) :
    m.rank a c + i = d.l + d.rho + m.e a c := by
  have hm := m.mixed a c
  rw [row_loss ha, col_loss hc] at hm
  obtain ⟨_, _, _⟩ := ha
  obtain ⟨_, _, _⟩ := hc
  omega

theorem basis_at_iff (m : Model d) {i : Nat} {a : d.Left} {c : d.Right}
    (ha : RowAt d i a) (hc : ColAt d i c) :
    IsBasis m a c ↔ m.e a c = i := by
  have hr := level_rank m ha hc
  obtain ⟨_, _, _⟩ := ha
  obtain ⟨_, _, _⟩ := hc
  unfold IsBasis
  omega

/-- Levels zero and k carry no further mixed tests. -/
theorem endpoint_perfect (m : Model d) {i : Nat} {a : d.Left} {c : d.Right}
    (ha : RowAt d i a) (hc : ColAt d i c) (hend : i = 0 ∨ i = d.k) :
    m.e a c = i := by
  have hi := m.left_bound a c
  have lo := m.lower_bound a c
  rw [row_loss ha] at hi
  rw [row_loss ha, col_loss hc] at lo
  omega

/-- The table can be read from either a reference model's bases or the
candidate's pairing, and only the interior levels need to be tested. -/
def Interior (ref cand : Model d) : Prop :=
  ∀ i, 0 < i → i < d.k → ∀ a c, RowAt d i a → ColAt d i c →
    (IsBasis ref a c ↔ cand.e a c = i)

theorem sameBases_iff (ref cand : Model d) :
    (∀ a c, IsBasis ref a c ↔ IsBasis cand a c) ↔ Interior ref cand := by
  constructor
  · intro h i _ _ a c ha hc
    exact (h a c).trans (basis_at_iff cand ha hc)
  · intro h
    have agree : ∀ i, i ≤ d.k → ∀ a c, RowAt d i a → ColAt d i c →
        (IsBasis ref a c ↔ IsBasis cand a c) := by
      intro i hi a c ha hc
      by_cases endpt : i = 0 ∨ i = d.k
      · exact ⟨fun _ => (basis_at_iff cand ha hc).mpr (endpoint_perfect cand ha hc endpt),
          fun _ => (basis_at_iff ref ha hc).mpr (endpoint_perfect ref ha hc endpt)⟩
      · exact (h i (by omega) (by omega) a c ha hc).trans (basis_at_iff cand ha hc).symm
    intro a c
    constructor
    · intro hb
      obtain ⟨i, hi, ha, hc, _⟩ := (basis_iff ref a c).mp hb
      exact (agree i hi a c ha hc).mp hb
    · intro hb
      obtain ⟨i, hi, ha, hc, _⟩ := (basis_iff cand a c).mp hb
      exact (agree i hi a c ha hc).mpr hb

/-- In the application score a c b t is the cardinality of the intersection
of the subsets indexed by (a,c) and (b,t). The two clauses say that the rank
is the attained maximum score against a basis. -/
def Recovered (m : Model d)
    (score : d.Left → d.Right → d.Left → d.Right → Nat) : Prop :=
  (∀ a c b t, IsBasis m b t → score a c b t ≤ m.rank a c) ∧
  (∀ a c, ∃ b t, IsBasis m b t ∧ score a c b t = m.rank a c)

/-- For two models on the same local data with ordinary rank recovery, all
ranks agree exactly when the interior Boolean comparison succeeds. -/
theorem rank_iff (ref cand : Model d)
    (score : d.Left → d.Right → d.Left → d.Right → Nat)
    (hr : Recovered ref score) (hs : Recovered cand score) :
    (∀ a c, ref.rank a c = cand.rank a c) ↔ Interior ref cand := by
  rw [← sameBases_iff]
  constructor
  · intro h a c
    unfold IsBasis
    rw [h a c]
  · intro h a c
    obtain ⟨b, t, hb, eb⟩ := hr.2 a c
    obtain ⟨u, v, hu, eu⟩ := hs.2 a c
    have le := hs.1 a c b t ((h b t).mp hb)
    have ge := hr.1 a c u v ((h u v).mpr hu)
    omega

theorem low_connectivity (ref cand : Model d)
    (score : d.Left → d.Right → d.Left → d.Right → Nat)
    (hr : Recovered ref score) (hs : Recovered cand score) (hk : d.k ≤ 1) :
    ∀ a c, ref.rank a c = cand.rank a c := by
  apply (rank_iff ref cand score hr hs).mpr
  intro i hi hi'
  omega

end MatroidCompatibility.Bases
