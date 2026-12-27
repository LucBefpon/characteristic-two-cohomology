import PhaseTwo.HeightCommutantWeight

/-! # Simultaneous rational torus decomposition before and after an intertwiner -/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {R : Type} [CommRing R] [Algebra K R] {X : G.frobeniusTwist.AlgebraAction R}
    [Algebra.FiniteType K A]
    {S : Type} [CommRing S] [Algebra L S] {e : R →+* S}
    {Y : (G.extendField L).AlgebraAction S} {p : GroundSection.Model d X Y e}
open GroundSection UpperField

theorem eigen_of_ground (p : Model d X Y e) (hs : Matches F σ)
    {a : F.P} {x : R} (hx : Weight σ X a x) :
    Eigen d a (p.E (e x)) := by
  apply eigen_cartan
  apply (eigen_torus p hs _ _).mpr
  rw [HeightKernel.along_scalar p.geo.scalar p.geo.coaction σ,hx,p.geo.scalar.coactionMap_tmul]

theorem simultaneous (p : Model d X Y e) (hs : Matches F σ)
    (T : R →ₗ[K] R) (hT : X.rep.Intertwines X.rep T) (x : R) :
    ∃ (s : Finset F.P) (v : F.P → R),
      (∀ b, Eigen d b (p.E (e (v b)))) ∧
      (∀ b, Eigen d b (p.E (e (T (v b))))) ∧ ∑ b ∈ s, v b = x := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let W := d.split p.geo.ordinary.rep
  let j := Untwist.of L S
  let z := j (e x)
  let w := fun a => j.symm (W.proj a z)
  let v := fun a => p.geo.scalar.part u (w a)
  have hw (a : F.P) : Weight σ X a (v a) := by
    apply eigen_part p.geo.scalar (HeightKernel.along_scalar p.geo.scalar p.geo.coaction σ)
    apply (eigen_torus p hs _ _).mp
    change j (j.symm _) ∈ _
    rw [RingEquiv.apply_symm_apply]
    exact W.weight_proj a z
  refine ⟨W.support z,v,fun b => eigen_of_ground p hs (hw b),
    fun b => eigen_of_ground p hs (preserves_weight hT (hw b)),?_⟩
  unfold v w
  rw [← map_sum,← map_sum,W.sum_proj]
  change p.geo.scalar.part u (j.symm (j (e x))) = x
  rw [RingEquiv.symm_apply_apply,p.geo.scalar.part_apply,hu,one_smul]

end
end PhaseTwo.HeightCommutant
