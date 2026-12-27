import PhaseTwo.ManuscriptLatePerpendicularChart
import PhaseTwo.ManuscriptLateEtaleGroup
import PhaseTwo.ManuscriptLateClassicalCover

/-! # Theorem 12.6, passing a counterexample to the simply connected cover -/
namespace PhaseTwo.ManuscriptLate.Perpendicular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.Residual PhaseTwo.Rep PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1020000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B} {ι : M.Hom G}
    {F : G.Flag} {D : M.Flag} {d : F.Data} {e : D.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}
    [IsAlgClosed K]
open CharTwo.DegreeTable
variable {r k : ℕ} {R : CartanSystem r} {S : CartanSystem k}
variable [CharP K 2] [Algebra.FiniteType K A]

theorem cover_diagram [Algebra.FiniteType K B] (red : G.Reductive) (rh : M.Reductive)
    (hπ : CentralIsogeny ι) (ht : HasType d R) (e : D.Data) : Nonempty (HasType e R) := by
  let W := hπ.pushFlag rh red D
  obtain ⟨b⟩ := W.data_exists red
  obtain ⟨_,⟨c⟩⟩ := AffineGroup.Isomorphism.inner_alignment red W F
  have hi := hπ.characterPull_injective rh red D
  obtain ⟨g,hg⟩ := Classical.cartan_transport (d := b) (e := e)
    (hπ.characterPull rh red D) (hπ.roots_image_eq rh red e b)
    (fun _ _ _ _ h => hi h) (fun _ _ _ _ _ _ h => hi (by rw [map_add,h]))
    (fun a _ hb => hπ.pair_push rh red e b hb (hπ.root_pull rh red e b hb) a)
  let f := DRefine.nodes c b d
  refine ⟨⟨(ht.simpleEquiv.trans f).trans g,fun i j => ?_⟩⟩
  exact (hg (f (ht.simpleEquiv i)) (f (ht.simpleEquiv j))).symm.trans
    ((DRefine.entries c b d _ _).trans (ht.cartan i j))

theorem to_cover (red : G.Reductive) (ht : HasType d R)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) : ReducedType K R := by
  obtain ⟨h,⟨B,_,_,_,M,π,hπ,he⟩⟩ := reduced_cover red (Or.inr hr)
  have hm := (semisimple_isogeny_iff red hπ.reductive hπ.isogeny).mpr h
  obtain ⟨D⟩ := flag_existence K M hπ.reductive
  obtain ⟨e⟩ := D.data_exists hπ.reductive
  exact ⟨B,inferInstance,inferInstance,inferInstance,M,D,e,hm,hπ.simply,
    cover_diagram red hπ.reductive hπ.isogeny ht e,
    (EtalePower.group_reduced_iff hπ.reductive hπ.isogeny he).mp hr⟩

end
end PhaseTwo.ManuscriptLate.Perpendicular
