import PhaseTwo.ManuscriptLateClassicalCover
import CharTwo.LocalTorusNormal

/-! # Corollary 12.5, the restricted nullcone of the commutator subgroup

Every conjugate of a cascade vector lies in the Lie algebra of the
derived subgroup. This proves injectivity of the pullback on the dense
orbit. Surjectivity follows by lifting the linear coordinates.
-/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Residual PhaseTwo.Rep
open CharTwo.Vertex CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B} {ι : L.Hom G}
    {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {r : ℕ} {T : L.Torus r} {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.AlgebraAction MvPolynomial
variable [Algebra.FiniteType K B]

omit [IsAlgClosed K] in
theorem closed_cone (h : ι.ClosedImmersion) : Function.Surjective ι.pullN := by
  have hq : Function.Surjective ι.pullQ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨algebraMap K G.Q c,by rw [C_eq_algebraMap,AlgHom.commutes]⟩
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y,map_add _ _ _⟩
    | mul_X a i ha =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,hy⟩ := h (L.coordLift i)
      exact ⟨x * G.linearJet y,by rw [map_mul,Hom.pullQ_linearJet,hy,L.linearJet_coordLift]⟩
  intro a
  obtain ⟨p,rfl⟩ := L.polyD.restrict_surjective a
  obtain ⟨q,rfl⟩ := hq p
  exact ⟨G.polyD.restrict q,Hom.pullN_restrict _ _⟩

theorem derived_cone (red : G.Reductive) (h : ι.ClosedImmersion)
    (hi : (ι.point (R := K)).range = _root_.commutator (G.Point K)) :
    Function.Bijective ι.pullN := by
  refine ⟨?_,closed_cone h⟩
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨q⟩ := d.cascadeParameters_exist red
  obtain ⟨_,hx,ho,_⟩ := q.manuscript red
  have hm : q.X ∈ subgroupLie (_root_.commutator (G.Point K)) := by
    apply Submodule.sum_mem
    intro i _
    exact (q.root i).minus.vector_in (fun t => (root_mem _ (d.recursion.subset i.property) t).2)
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply orbit_separates red.smooth ho.lie.locus_embedding
  intro g
  have hg := Hull.normal_ad (inferInstance : (_root_.commutator (G.Point K)).Normal) hm g
  rw [← hi] at hg
  obtain ⟨y,hy⟩ := tangent_lift h hg
  have hz : L.rsq y = 0 := by
    apply ι.inj_tangent h
    rw [map_zero]
    exact (ι.tangent_sq y).trans (by change G.rsq (ι.tangent y) = 0; rw [hy,localAd_sq,hx,map_zero])
  rw [orbitAt_eval,← AlgHom.comp_apply,
    ← coneEval_translate red.smooth _ hx g (ConeDescent.tangent_rsq_zero ι hz) hy.symm,
    ← ConeDescent.point_eval ι y hz,ha,map_zero]

end
end PhaseTwo.ManuscriptLate.Classical
