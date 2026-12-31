module

public import Mathlib.LinearAlgebra.Dual.Basis
public import MatroidCompatibility.Block
public import MatroidCompatibility.Bases

/-!
# The pairing interpretation of the quotient ranks

Write the map on ker Y as f ∘ t, with t taking values in the boundary H.
The right embedding in the paper is the dual map of t. For any coefficient
subspace S of ker Y the right trace is the inverse image of the annihilator
of S under this dual map. The dimension calculation does not need f to be
injective or t to be surjective.

The final definition constructs the numeric model used by the basis argument
from these linear data and the individual dimension identities on each side.
-/

@[expose] public section

noncomputable section

namespace MatroidCompatibility.Pairing

open Module

variable {K E H V W : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Factor a linear map through any boundary space of the same dimension
as its range. Both the upper embedding and the dual right map are injective. -/
theorem exists_factor [FiniteDimensional K V] [FiniteDimensional K H]
    (F : E →ₗ[K] V) (hk : finrank K H = finrank K (LinearMap.range F)) :
    ∃ (f : H →ₗ[K] V) (t : E →ₗ[K] H), Function.Injective f ∧
      Function.Surjective t ∧ Function.Injective t.dualMap ∧ F = f.comp t := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hk
  let t := e.symm.toLinearMap.comp F.rangeRestrict
  have ht : Function.Surjective t := e.symm.surjective.comp F.surjective_rangeRestrict
  refine ⟨(LinearMap.range F).subtype.comp e.toLinearMap, t,
    Subtype.val_injective.comp e.injective, ht, LinearMap.dualMap_injective_of_surjective ht, ?_⟩
  apply LinearMap.ext
  intro x
  change F x = (e (e.symm (F.rangeRestrict x))).val
  rw [e.apply_symm_apply]
  rfl

/-- Pull a right-hand flat back along the dual of the boundary projection. -/
def right (t : E →ₗ[K] H) (S : Submodule K E) : Submodule K (Dual K H) :=
  S.dualAnnihilator.comap t.dualMap

theorem right_eq (t : E →ₗ[K] H) (S : Submodule K E) :
    right t S = (S.map t).dualAnnihilator := by
  apply SetLike.ext
  intro φ
  rw [right, Submodule.mem_comap, Submodule.mem_dualAnnihilator,
    Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · intro h x hx
    exact h (t x) ⟨x, hx, rfl⟩

/-- The boundary image is the annihilator in H of the right trace. -/
theorem image_eq (t : E →ₗ[K] H) (S : Submodule K E) :
    S.map t = (right t S).dualCoannihilator := by
  rw [right_eq]
  refine le_antisymm (Submodule.le_dualAnnihilator_dualCoannihilator _) ?_
  intro x hx
  by_contra h
  obtain ⟨φ, hφ, hzero⟩ := Submodule.exists_le_ker_of_notMem h
  apply hφ
  exact (Submodule.mem_dualCoannihilator x).mp hx φ
    ((Submodule.mem_dualAnnihilator φ).mpr fun y hy => hzero hy)

/-- Rank of the pairing, using the map Q → P* given by restriction. -/
def rank (P : Submodule K H) (Q : Submodule K (Dual K H)) : ℕ :=
  finrank K (Q.map P.dualRestrict)

private theorem map_nullity [FiniteDimensional K H] (N : Submodule K H) (L : H →ₗ[K] V) :
    finrank K (N.map L) + finrank K ↥(N ⊓ L.ker) = finrank K N := by
  have h := (L.comp N.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq N _, LinearMap.ker_comp, Submodule.map_comap_eq,
    Submodule.range_subtype] at h
  exact h

variable [FiniteDimensional K H]

private theorem dim_ann (N : Submodule K H) :
    finrank K N + finrank K N.dualAnnihilator = finrank K H := by
  let e := (Module.finBasis K H).toDualEquiv
  let : FiniteDimensional K (Dual K H) := e.finiteDimensional
  have hs : Function.Surjective N.dualRestrict := by
    intro φ
    obtain ⟨l, hl⟩ := φ.exists_extend
    exact ⟨l, hl⟩
  have h := N.dualRestrict.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top,
    ← (Module.finBasis K N).toDualEquiv.finrank_eq, ← e.finrank_eq] at h
  exact h

theorem rank_bounds (P : Submodule K H) (Q : Submodule K (Dual K H)) :
    rank P Q ≤ finrank K P ∧ rank P Q ≤ finrank K Q := by
  let : FiniteDimensional K (Dual K H) := (Module.finBasis K H).toDualEquiv.finiteDimensional
  let e := (Module.finBasis K P).toDualEquiv
  let : FiniteDimensional K (Dual K P) := e.finiteDimensional
  exact ⟨(Q.map P.dualRestrict).finrank_le.trans_eq e.finrank_eq.symm,
    Submodule.finrank_map_le _ _⟩

/-- The equality behind the mixed rank formula, with subtractions cleared. -/
theorem image_rank (N : Submodule K H) (f : H →ₗ[K] V) (U : Submodule K V) :
    finrank K ((N.map f).map U.mkQ) + finrank K (U.comap f) +
      finrank K N.dualAnnihilator = finrank K H + rank (U.comap f) N.dualAnnihilator := by
  let : FiniteDimensional K (Dual K H) := (Module.finBasis K H).toDualEquiv.finiteDimensional
  have h := map_nullity N (U.mkQ.comp f)
  rw [Submodule.map_comp, LinearMap.ker_comp, Submodule.ker_mkQ] at h
  have d := map_nullity N.dualAnnihilator (U.comap f).dualRestrict
  rw [Submodule.dualRestrict_ker_eq_dualAnnihilator, ← Submodule.dualAnnihilator_sup_eq] at d
  have hn := dim_ann (N ⊔ U.comap f)
  have hc := Submodule.finrank_sup_add_finrank_inf_eq N (U.comap f)
  unfold rank
  omega

/-- Equation (2) for the quotient-rank function of the block criterion. -/
theorem quotientRank_eq (Y : E →ₗ[K] W) (f : H →ₗ[K] V) (t : Y.ker →ₗ[K] H)
    (U : Submodule K V) (B : Submodule K E) :
    Block.quotientRank Y (f.comp t) U B + finrank K (U.comap f) +
      finrank K (right t (B.comap Y.ker.subtype)) =
      finrank K H + rank (U.comap f) (right t (B.comap Y.ker.subtype)) := by
  unfold Block.quotientRank Block.imageAt
  rw [Submodule.map_comp, right_eq]
  exact image_rank _ _ _

/-- Feed the actual mixed dimensions into the equal-level basis theorem.
The hypotheses on ranks are all local. The only linking equation says that
the upper block restricts on the kernel of Y to the chosen factorization. -/
def model [FiniteDimensional K V] [FiniteDimensional K W]
    (d : Bases.Cut) (Y : E →ₗ[K] W) (D : E →ₗ[K] V)
    (U : d.Left → Submodule K V) (B : d.Right → Submodule K E)
    (f : H →ₗ[K] V) (t : Y.ker →ₗ[K] H) (hD : D.comp Y.ker.subtype = f.comp t)
    (hk : finrank K H = d.k)
    (hl : ∀ a, finrank K (U a) = d.L a)
    (hr : ∀ c, finrank K ((B c).map Y) + d.sizeC c = d.Z c + d.rho)
    (hp : ∀ a, finrank K ((U a).comap f) = d.L a - d.L₀ a)
    (hq : ∀ c, finrank K (right t ((B c).comap Y.ker.subtype)) = d.Z c - d.Z₀ c) :
    Bases.Model d where
  rank a c := finrank K (Block.mixed Y D (U a) (B c))
  e a c := rank ((U a).comap f) (right t ((B c).comap Y.ker.subtype))
  mixed a c := by
    have h := quotientRank_eq Y f t (U a) (B c)
    rw [hp a, hq c, hk] at h
    rw [Block.rank_formula, hD, hl a]
    have hc := hr c
    omega
  left_bound a c := by
    rw [← hp a]
    exact (rank_bounds _ _).1
  right_bound a c := by
    rw [← hq c]
    exact (rank_bounds _ _).2
  lower_bound a c := by
    have h := quotientRank_eq Y f t (U a) (B c)
    rw [hp a, hq c, hk] at h
    omega

end MatroidCompatibility.Pairing
