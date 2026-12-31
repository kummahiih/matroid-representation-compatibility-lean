module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod

/-!
# The block rank criterion

Fix the lower block Y. A left label specifies a subspace U of the upper
ambient space, a right label a coefficient subspace B. For an upper block D
the mixed span consists of all (u + D b, Y b) with u in U and b in B.
Only the restriction of D to the kernel of Y affects the mixed ranks.

The results work over any field. They use arbitrary indexed subspaces, so
repetitions, the empty set of columns, and zero-dimensional spans are allowed.
-/

@[expose] public section

noncomputable section

namespace MatroidCompatibility.Block

open Module

variable {K V E W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
  [AddCommGroup W] [Module K W]

/-- Column span of the mixed block with left span U and right coefficients B. -/
def mixed (Y : E →ₗ[K] W) (D : E →ₗ[K] V) (U : Submodule K V) (B : Submodule K E) :
    Submodule K (V × W) :=
  LinearMap.range ((U.subtype.coprod (D.comp B.subtype)).prod
    ((Y.comp B.subtype).comp (LinearMap.snd K U B)))

/-- Image under F of the vectors of ker Y supported in B. -/
def imageAt (Y : E →ₗ[K] W) (F : Y.ker →ₗ[K] V) (B : Submodule K E) :
    Submodule K V :=
  (B.comap Y.ker.subtype).map F

/-- Rank after passing from V to the quotient by U. -/
def quotientRank (Y : E →ₗ[K] W) (F : Y.ker →ₗ[K] V)
    (U : Submodule K V) (B : Submodule K E) : ℕ :=
  finrank K ((imageAt Y F B).map U.mkQ)

private theorem dim_parts [FiniteDimensional K E]
    (S : Submodule K E) (f : E →ₗ[K] W) :
    finrank K S = finrank K (S.map f) + finrank K ↥(S ⊓ f.ker) := by
  have hk : (f.comp S.subtype).ker.map S.subtype = S ⊓ f.ker := by
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
  rw [← hk, Submodule.finrank_map_subtype_eq]
  have h := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  exact h.symm

private theorem dim_sup [FiniteDimensional K V] (U Q : Submodule K V) :
    finrank K ↥(U ⊔ Q) = finrank K U + finrank K (Q.map U.mkQ) := by
  have hm : (U ⊔ Q).map U.mkQ = Q.map U.mkQ := by
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
      have hz : U.mkQ u = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hu
      exact ⟨q, hq, by rw [map_add, hz, zero_add]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, Submodule.mem_sup_right hq, rfl⟩
  rw [dim_parts (U ⊔ Q) U.mkQ, hm, Submodule.ker_mkQ,
    inf_eq_right.mpr le_sup_left, Nat.add_comm]

/-- The lower projection of the mixed span has image Y(B). -/
theorem lower_image (Y : E →ₗ[K] W) (D : E →ₗ[K] V)
    (U : Submodule K V) (B : Submodule K E) :
    (mixed Y D U B).map (LinearMap.snd K V W) = B.map Y := by
  apply SetLike.ext
  intro w
  constructor
  · rintro ⟨_, ⟨⟨u, b⟩, rfl⟩, rfl⟩
    exact ⟨b.val, b.property, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨(0, ⟨b, hb⟩), rfl⟩, rfl⟩

/-- In the upper summand the kernel of the projection is U + D(B ∩ ker Y). -/
theorem lower_kernel (Y : E →ₗ[K] W) (D : E →ₗ[K] V)
    (U : Submodule K V) (B : Submodule K E) :
    mixed Y D U B ⊓ (LinearMap.snd K V W).ker =
      (U ⊔ imageAt Y (D.comp Y.ker.subtype) B).map (LinearMap.inl K V W) := by
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨⟨⟨u, b⟩, rfl⟩, hy⟩
    change Y b.val = 0 at hy
    refine ⟨u.val + D b.val, Submodule.mem_sup.mpr ?_, ?_⟩
    · exact ⟨u.val, u.property, D b.val, ⟨⟨b.val, hy⟩, b.property, rfl⟩, rfl⟩
    · exact Prod.ext rfl hy.symm
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨(⟨u, hu⟩, ⟨b.val, hb⟩), ?_⟩, ?_⟩
    · exact Prod.ext rfl b.property
    · exact LinearMap.mem_ker.mpr rfl

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- The mixed rank is the sum of the two minor ranks and the quotient rank
of the restriction of D to the right kernel. -/
theorem rank_formula (Y : E →ₗ[K] W) (D : E →ₗ[K] V)
    (U : Submodule K V) (B : Submodule K E) :
    finrank K (mixed Y D U B) =
      finrank K U + finrank K (B.map Y) + quotientRank Y (D.comp Y.ker.subtype) U B := by
  have h (Q : Submodule K V) : finrank K (Q.map (LinearMap.inl K V W)) = finrank K Q := by
    have hi : Function.Injective ((LinearMap.inl K V W).comp Q.subtype) := by
      intro x y he
      exact Subtype.ext (congrArg Prod.fst he)
    have hh := LinearMap.finrank_range_of_inj hi
    rw [LinearMap.range_comp, Submodule.range_subtype] at hh
    exact hh
  unfold quotientRank
  rw [dim_parts (mixed Y D U B) (LinearMap.snd K V W), lower_image, lower_kernel,
    h, dim_sup, ← Nat.add_assoc, Nat.add_comm (finrank K (B.map Y)) (finrank K U)]

/-- An entire table of mixed ranks can be attained by one upper block
exactly when one map on ker Y attains the whole quotient rank table. -/
theorem exists_block_iff {ι κ : Type*} (Y : E →ₗ[K] W)
    (U : ι → Submodule K V) (B : κ → Submodule K E) (d : ι → κ → ℕ) :
    (∃ D : E →ₗ[K] V, ∀ i j, finrank K (mixed Y D (U i) (B j)) =
      finrank K (U i) + finrank K ((B j).map Y) + d i j) ↔
    (∃ F : Y.ker →ₗ[K] V, ∀ i j, quotientRank Y F (U i) (B j) = d i j) := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D.comp Y.ker.subtype, fun i j => ?_⟩
    have h := hD i j
    rw [rank_formula] at h
    exact Nat.add_left_cancel h
  · rintro ⟨F, hF⟩
    obtain ⟨D, hD⟩ := F.exists_extend
    exact ⟨D, fun i j => by rw [rank_formula, hD, hF]⟩

omit [FiniteDimensional K W] in
/-- Empty left span and all right coefficients recover the rank of F. -/
theorem rank_at_full (Y : E →ₗ[K] W) (F : Y.ker →ₗ[K] V) :
    quotientRank Y F ⊥ ⊤ = finrank K (LinearMap.range F) := by
  have h := dim_sup (⊥ : Submodule K V) (imageAt Y F ⊤)
  rw [bot_sup_eq, finrank_bot, Nat.zero_add] at h
  have he : imageAt Y F ⊤ = LinearMap.range F := by
    unfold imageAt
    rw [Submodule.comap_top, Submodule.map_top]
  unfold quotientRank
  exact h.symm.trans (by rw [he])

omit [FiniteDimensional K W] in
/-- If the indexed table contains the empty left label and full right label,
the corresponding entry of the defect table is the rank of the map F. -/
theorem rank_of_table {ι κ : Type*} (Y : E →ₗ[K] W)
    (U : ι → Submodule K V) (B : κ → Submodule K E) (d : ι → κ → ℕ)
    (F : Y.ker →ₗ[K] V) (hF : ∀ i j, quotientRank Y F (U i) (B j) = d i j)
    (i : ι) (j : κ) (hi : U i = ⊥) (hj : B j = ⊤) :
    finrank K (LinearMap.range F) = d i j := by
  rw [← hF i j, hi, hj, rank_at_full]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- Two lifts with the same restriction differ by a linear row shear. -/
theorem difference_factors (Y : E →ₗ[K] W) (D D' : E →ₗ[K] V)
    (h : D.comp Y.ker.subtype = D'.comp Y.ker.subtype) :
    ∃ H : W →ₗ[K] V, H.comp Y = D - D' := by
  have hz : Y.ker ≤ (D - D').ker := by
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (LinearMap.congr_fun h ⟨x, hx⟩))
  let G := Y.ker.liftQ (D - D') hz
  obtain ⟨H, hH⟩ := (G.comp Y.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨H, ?_⟩
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun hH ⟨Y x, ⟨x, rfl⟩⟩
  change H (Y x) = G (Y.quotKerEquivRange.symm ⟨Y x, _⟩) at e
  exact e.trans (congrArg G (Y.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩))

section Transport

variable {V' E' W' : Type*} [AddCommGroup V'] [Module K V']
  [AddCommGroup E'] [Module K E'] [AddCommGroup W'] [Module K W']

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem mem_mixed (Y : E →ₗ[K] W) (D : E →ₗ[K] V)
    (U : Submodule K V) (B : Submodule K E) (z : V × W) :
    z ∈ mixed Y D U B ↔ ∃ u ∈ U, ∃ b ∈ B, (u + D b, Y b) = z := by
  constructor
  · rintro ⟨⟨u, b⟩, rfl⟩
    exact ⟨u.val, u.property, b.val, b.property, rfl⟩
  · rintro ⟨u, hu, b, hb, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨b, hb⟩), rfl⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- Transport by a change of upper and lower bases and an invertible
change of coefficient variables. A diagonal change preserves every
coordinate subspace and specializes this to column rescalings. -/
theorem rank_invariant (Y : E →ₗ[K] W) (D : E →ₗ[K] V)
    (U : Submodule K V) (B : Submodule K E)
    (P : V ≃ₗ[K] V') (Q : W ≃ₗ[K] W') (S : E' ≃ₗ[K] E)
    (Y' : E' →ₗ[K] W') (D' : E' →ₗ[K] V')
    (hy : ∀ b, Y' b = Q (Y (S b))) (hd : ∀ b, D' b = P (D (S b))) :
    finrank K (mixed Y' D' (U.map P.toLinearMap) (B.comap S.toLinearMap)) =
      finrank K (mixed Y D U B) := by
  have he : mixed Y' D' (U.map P.toLinearMap) (B.comap S.toLinearMap) =
      (mixed Y D U B).map (P.prodCongr Q).toLinearMap := by
    apply SetLike.ext
    intro z
    constructor
    · intro hz
      obtain ⟨_, ⟨u, hu, rfl⟩, b, hb, rfl⟩ := (mem_mixed _ _ _ _ _).mp hz
      refine ⟨(u + D (S b), Y (S b)), (mem_mixed _ _ _ _ _).mpr ⟨u, hu, S b, hb, rfl⟩, ?_⟩
      change (P (u + D (S b)), Q (Y (S b))) = (P u + D' b, Y' b)
      rw [hd, hy, map_add]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, b, hb, rfl⟩ := (mem_mixed _ _ _ _ _).mp hx
      refine (mem_mixed _ _ _ _ _).mpr ⟨P u, ⟨u, hu, rfl⟩, S.symm b, ?_, ?_⟩
      · change S (S.symm b) ∈ B
        rw [S.apply_symm_apply]
        exact hb
      · change (P u + D' (S.symm b), Y' (S.symm b)) = (P (u + D b), Q (Y b))
        rw [hd, hy, S.apply_symm_apply, map_add]
  rw [he]
  exact (P.prodCongr Q).finrank_map_eq _

end Transport

end MatroidCompatibility.Block
