import CharTwo.MiddleRows

/-!
# The ordinary Peter–Weyl bound in the given characteristic

No integral model, generic simple modules or ordinary dimension
assumptions are needed. The proof uses the actual regular representation
and the ordinary filtration attached to the given character lattice.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false
variable {K A J : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

theorem BigCell.lower_of_rows {W : Weights K (G.Point K) J} (B : BigCell W)
    {R : Rows B.weights} [∀ i, Module.Finite K (G.Induced W i)]
    (hc : B.Covers R) (h : ∀ n, Function.Surjective (B.rows R n)) : B.Lower R := by
  intro m
  induction m with
  | zero => simp
  | succ n ih =>
    let D := (B.stages n).space
    let E := (B.stages (n+1)).space
    let L := B.rows R n
    let : Module.Finite K E := (B.stage_upper hc (n+1)).1
    have hle : D ≤ E := B.decomposition.level_mono
      (show heightCut n ≤ heightCut (n+1) by unfold heightCut; omega)
    let f : D →ₗ[K] L.ker := (Submodule.inclusion hle).codRestrict L.ker
      (fun x => (B.rows_kernel hc n _).mpr x.property)
    have hf : Function.Injective f := fun x y e =>
      Subtype.ext (congrArg (fun z : L.ker => z.val.val) e)
    have hk := LinearMap.finrank_le_finrank_of_injective hf
    have he := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥E)
      (V₂ := B.FactorsAt R n) L
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (h n)
    rw [hr,finrank_top,B.rank_factors] at he
    rw [Finset.sum_range_succ,← he,add_comm (B.size R n)]
    exact Nat.add_le_add_right (ih.trans hk) _

namespace Flag.Data
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}

theorem SectionData.ordinary_lower [IsDomain A] (q : d.SectionData)
    (h : q.parameters.RootSpaces) (hc : F.T.SelfCentralizing) (hr : d.NoDouble) (s : G.Smooth) :
    d.OrdinaryLower := by
  let : ∀ i, Module.Finite K (G.Induced d.boundedWeights i) := q.finite
  apply (q.parameters.dimensionBound_iff q.positive q.representative q.dense q.opposes q.expansion).mp
  exact q.cell.lower_of_rows q.covers (q.rows_surjective h hc hr s)

theorem RootRank.ordinary_lower (rank : d.RootRank) (red : G.Reductive) (hr : d.NoDouble) :
    d.OrdinaryLower := by
  let := red.domain
  exact (rank.sectionData hr red).ordinary_lower (rank.spaces hr) rank.central hr red.smooth

theorem RootRank.ordinary_dimension (rank : d.RootRank) (red : G.Reductive) (hr : d.NoDouble)
    (m : ℕ) :
    Module.Finite K (d.ordinaryStage m) ∧
      Module.finrank K (d.ordinaryStage m) = ∑ n ∈ Finset.range m, d.ordinarySize n := by
  let q := rank.sectionData hr red
  have hu := q.parameters.ordinaryUpper q.positive q.representative q.dense q.opposes q.expansion m
  exact ⟨hu.1, Nat.le_antisymm hu.2 (rank.ordinary_lower red hr m)⟩

end Flag.Data
end
end CharTwo.AffineGroup
