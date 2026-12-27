import PhaseTwo.CentralCocycleSections

/-!
# The weight-zero costandard module is trivial

Its regular representatives form a finite-dimensional algebra inside
the domain of global functions, hence consist of constants.
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem proper_zero {i : F.P} (hi : d.Dominant i) (h : d.properHeight i = 0) : i = 0 := by
  apply d.coroots_central_ext
  · intro a ha
    rw [zero_pair]
    have ht := d.height_le_proper i
    rw [height_sum,h] at ht
    exact le_antisymm ((Finset.single_le_sum hi ha).trans ht) (hi _ ha)
  · intro j
    rw [zero_pair]
    have ht : d.centralSize i ≤ d.properHeight i := le_add_of_nonneg_left hi.nonneg
    rw [h] at ht
    exact abs_nonpos_iff.mp ((Finset.single_le_sum (f := fun k => |Lattice.pair i (d.central k)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans ht)

omit [CharP K 2] in
theorem trivial_sections [IsDomain A] (q : d.SectionData) (v : d.nabla 0) (g : G.Point K) :
    inducedAct d.weights 0 g v = v := by
  let B : Subalgebra K A := {
    carrier := d.inducedSpace 0
    zero_mem' := (d.inducedSpace 0).zero_mem
    add_mem' := fun hx hy => (d.inducedSpace 0).add_mem hx hy
    one_mem' := inducedSpace_one
    mul_mem' := fun hx hy => by
      have h := inducedSpace_mul (d := d) (i := 0) (j := 0) hx hy
      rw [zero_add] at h
      exact h
    algebraMap_mem' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (d.inducedSpace 0).smul_mem c inducedSpace_one }
  let f : B →ₗ[K] d.nabla 0 :=
    (G.regular.toLinearMap.comp B.val.toLinearMap).codRestrict _ (fun x =>
      d.mem_inducedSpace.mp x.property)
  let : Module.Finite K (d.nabla 0) := q.finite 0
  let : Module.Finite K B := Module.Finite.of_injective f (fun _ _ he =>
    Subtype.ext (q.big.regular_injective (congrArg Subtype.val he)))
  let := Algebra.IsIntegral.of_finite K B
  obtain ⟨x,hx⟩ := v.property.1
  change G.regular x = v.val at hx
  have hx' : x ∈ B := d.mem_inducedSpace.mpr (hx.symm ▸ v.property)
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).surjective
    (⟨x,hx'⟩ : B)
  have hc' : algebraMap K A c = x := congrArg (fun z : B => z.val) hc
  apply Subtype.ext
  funext y
  change v.val (g⁻¹*y) = v.val y
  rw [← hx,← hc',regular_apply,regular_apply,AlgHom.commutes,AlgHom.commutes]

end PhaseTwo.CentralCocycle
