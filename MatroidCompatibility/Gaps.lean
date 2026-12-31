module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
Scalar consequences of the lattice reduction. The domain can be the fitting
lattices with the two scores, or the compatible edge set after the separate
rescalings. Attainment is explicit to avoid conventions on empty fibers.
-/

public section
namespace MatroidCompatibility.Gaps

structure Extrema {ι : Type} (a b : ι → ℝ) (A B J : ℝ) : Prop where
  upper : ∀ i, a i ≤ A
  lower : ∀ i, B ≤ b i
  bound : ∀ i, J ≤ b i - a i
  max_at : ∃ i, a i = A
  min_at : ∃ i, b i = B
  gap_at : ∃ i, b i - a i = J

variable {ι : Type} {a b : ι → ℝ} {A B J : ℝ}

theorem separate_le_joint (h : Extrema a b A B J) : B - A ≤ J := by
  obtain ⟨i, hi⟩ := h.gap_at
  linarith [h.upper i, h.lower i]

theorem equality_iff (h : Extrema a b A B J) :
    J = B - A ↔ ∃ i, a i = A ∧ b i = B := by
  constructor
  · intro e
    obtain ⟨i, hi⟩ := h.gap_at
    exact ⟨i, by linarith [h.upper i, h.lower i], by linarith [h.upper i, h.lower i]⟩
  · rintro ⟨i, ha, hb⟩
    exact le_antisymm (by linarith [h.bound i]) (separate_le_joint h)

/-- The hypothesis preserves the actual scores, including the selected scalings. -/
theorem splicing (h : Extrema a b A B J)
    (splice : ∀ i j, ∃ t, a t = a i ∧ b t = b j) : J = B - A := by
  obtain ⟨i, hi⟩ := h.max_at
  obtain ⟨j, hj⟩ := h.min_at
  obtain ⟨t, ht, hu⟩ := splice i j
  exact (equality_iff h).mpr ⟨t, ht.trans hi, hu.trans hj⟩

theorem pointwise_price (h : Extrema a b A B J) :
    0 < J ↔ ∀ i, ∃ t : ℝ, a i < t ∧ t < b i := by
  constructor
  · intro hj i
    exact ⟨(a i + b i)/2, by linarith [h.bound i], by linarith [h.bound i]⟩
  · intro hp
    obtain ⟨i, hi⟩ := h.gap_at
    obtain ⟨_, hl, hr⟩ := hp i
    linarith

theorem common_price (h : Extrema a b A B J) :
    0 < B - A ↔ ∃ t : ℝ, ∀ i, a i < t ∧ t < b i := by
  constructor
  · intro hp
    exact ⟨(A + B)/2, fun i => ⟨by linarith [h.upper i], by linarith [h.lower i]⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨i, hi⟩ := h.max_at
    obtain ⟨j, hj⟩ := h.min_at
    linarith [(ht i).1, (ht j).2]

theorem all_shifts (h : Extrema a b A B J) :
    (∀ s : ℝ, 0 < J + s ↔ 0 < (B - A) + s) ↔ J = B - A := by
  constructor
  · intro hall
    refine le_antisymm ?_ (separate_le_joint h)
    by_contra! hlt
    have := (hall (A - B)).mp (by linarith)
    linarith
  · intro e s
    rw [e]

/-- If the targets are unique optimizers in the respective class spaces,
a missing pair gives a strict discrepancy. -/
theorem missing_pair {X Y : Type} (x : ι → X) (y : ι → Y) (u : X) (v : Y)
    (h : Extrema a b A B J) (left : ∀ i, a i = A → x i = u)
    (right : ∀ i, b i = B → y i = v) (missing : ¬ ∃ i, x i = u ∧ y i = v) :
    B - A < J := by
  apply lt_of_le_of_ne (separate_le_joint h)
  intro eq
  obtain ⟨i, hi, hj⟩ := (equality_iff h).mp eq.symm
  exact missing ⟨i, left i hi, right i hj⟩

end MatroidCompatibility.Gaps
