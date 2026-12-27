import EveSpinConclusion
import PhaseTwo.RepContraction

/-! The actual intersection B ∩ Z_G((1+w)T) on field points. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {J : G.Flag}
  {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

/-- In the Borel, the neutral component in moving_group loses no points.
Thus the matched conjugators and the image of the Levi Borel use precisely
the printed intersection, with T₊ expressed by the given g. -/
theorem moving_intersection (red : G.Reductive) (d : J.Data)
    (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g) :
    J.plus ⊓ moving_group J g = J.plus ⊓ Subgroup.centralizer
      (Set.range fun t => J.T.τ t * (g⁻¹ * J.T.τ t * g)) := by
  rw [norm_points hw ((invol_iff _).mpr hi)]
  let C := Subgroup.centralizer (fixed_torus J g : Set (G.Point K))
  have hT : J.T.τ.range ≤ neutral C := (moving_data red d hw hi).2.2.1
  have he := hT.trans (neutral_le C)
  refine le_antisymm (inf_le_inf_left _ (neutral_le C)) ?_
  rintro x ⟨hb,hc⟩
  refine ⟨hb,?_⟩
  rw [(d.halves red).1] at hb
  obtain ⟨t,ht,u,hu,rfl⟩ := J.T.half_mem.mp hb
  have h : u ∈ C := by
    simpa only [inv_mul_cancel_left] using C.mul_mem (C.inv_mem (he ht)) hc
  refine (neutral C).mul_mem (hT ht) ?_
  have hr : u ∈ Set.range (fun z : Kˣ => J.T.flow d.twiceRho z u) :=
    ⟨1,J.T.flow_one _ _⟩
  apply subset_neutral _ (flow_connected J.T hu) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hr)
  rintro _ (rfl|⟨z,rfl⟩)
  · exact C.one_mem
  change J.T.flow d.twiceRho z u ∈ C
  rw [J.T.flow_eq]
  have hz := he (show J.T.τ (cocharacter d.twiceRho z) ∈ J.T.τ.range from ⟨_,rfl⟩)
  exact C.mul_mem (C.mul_mem hz h) (C.inv_mem hz)

#print axioms moving_intersection
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
