import TargetBridgeCover
import TargetBridgeDiagonal

/-! Transfer the global closed-image condition to ClosedDiagonal of
the computed cover, identifying the points with Affine.diagonalPoint. -/
namespace TargetBridge.Generic
open TopologicalSpace PrimeSpectrum Char2Atlas LRS Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K Y D : Type} [Field K] [TopologicalSpace Y] [PreirreducibleSpace Y]
    {P : LRS K Y} [∀ y, IsReduced (P.stalk y)] (g : Generic P) (h : LocallyFT P)
    {i j y : Y}

theorem eval_map (m : y ∈ (h.nb i).dom) (l : g.T h i ≤ g.sheaf.stalks y) :
    (g.stalkIso h y).toAlgHom.comp ((g.chart h i).eval ⟨y,m⟩) = Subalgebra.inclusion l :=
  AlgHom.ext fun a => Subtype.ext (point_values g (g.chart h i) (g.value h i) ⟨y,m⟩ a)

variable [∀ y, IsLocalRing (g.sheaf.stalks y)]

theorem diagonal_mem (m : y ∈ (h.nb i).dom) (n : y ∈ (h.nb j).dom)
    (l : g.T h i ≤ g.sheaf.stalks y) (r : g.T h j ≤ g.sheaf.stalks y)
    (a : g.T h i ⊗[K] g.T h j) :
    a ∈ (Affine.diagonalPoint l r).asIdeal ↔
      ¬ IsUnit (productMap ((g.chart h i).eval ⟨y,m⟩) ((g.chart h j).eval ⟨y,n⟩) a) := by
  let e := g.stalkIso h y
  have he : e.toAlgHom.comp
      (productMap ((g.chart h i).eval ⟨y,m⟩) ((g.chart h j).eval ⟨y,n⟩)) =
        productMap (Subalgebra.inclusion l) (Subalgebra.inclusion r) := by
    rw [comp_productMap]
    exact congrArg₂ productMap (g.eval_map h m l) (g.eval_map h n r)
  change (¬ IsUnit (productMap (Subalgebra.inclusion l) (Subalgebra.inclusion r) a)) ↔ _
  rw [← he, AlgHom.comp_apply]
  exact not_congr (isUnit_map_iff e _)

theorem diagonal_preimage [TopologicalSpace D] {M : LRS K D} {b : Binary P P M}
    {δ : Hom P M} (hd : IsDiagonal b δ) (i j : Y) :
    ((g.cover h).charts i).diagonal ((g.cover h).charts j) =
      (b.rectangle (g.chart h i) (g.chart h j)).pt ⁻¹' Set.range δ.pt := by
  ext q
  constructor
  · rintro ⟨z,hz,hz',rfl⟩
    have m : z ∈ (h.nb i).dom := g.chart_domain h i ▸ hz
    have n : z ∈ (h.nb j).dom := g.chart_domain h j ▸ hz'
    let l := ((g.cover h).charts i).le_at hz
    let r := ((g.cover h).charts j).le_at hz'
    have e : Affine.diagonalPoint l r = comap ((residue P z).comp
        (productMap ((g.chart h i).eval ⟨z,m⟩) ((g.chart h j).eval ⟨z,n⟩))).toRingHom ⊥ := by
      apply PrimeSpectrum.ext
      ext a
      exact (g.diagonal_mem h m n l r a).trans (residue_zero P z _).symm
    refine ⟨z, ?_⟩
    rw [e]
    exact (hd.through_residue _ _ m n).symm
  · rintro ⟨z, he⟩
    obtain ⟨m,n,eq⟩ := hd.kernel (g.chart h i) (g.chart h j) he.symm
    have hz : z ∈ ((g.cover h).charts i).domain := (g.chart_domain h i).symm ▸ m
    have hz' : z ∈ ((g.cover h).charts j).domain := (g.chart_domain h j).symm ▸ n
    refine ⟨z,hz,hz',PrimeSpectrum.ext ?_⟩
    ext a
    exact (eq a).trans (g.diagonal_mem h m n _ _ a).symm

theorem closed (hs : Separated P) : ClosedDiagonal (g.cover h).charts := by
  obtain ⟨D, _, M, b, δ, hd, hc⟩ := hs
  intro i j
  rw [g.diagonal_preimage h hd]
  exact hc.preimage (b.rectangle (g.chart h i) (g.chart h j)).cont

#print axioms eval_map
#print axioms diagonal_mem
#print axioms diagonal_preimage
#print axioms closed

end
end TargetBridge.Generic
