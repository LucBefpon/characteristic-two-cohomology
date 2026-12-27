import PhaseTwo.RepDMaximal
import PhaseTwo.DerivedCoverModel

/-!
# Algebraicity and closed immersion of the scalar torus
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

open _root_.PhaseTwo.Rep

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

namespace Principal
variable (q : Principal d) [IsDomain A] [IsIntegrallyClosed A]
  {D : Realization (Hull.scheme (_root_.commutator (G.Point K))) (Node d) q.X}

theorem torus_realization (red : G.Reductive) (h : q.Matches D)
    (hπ : CentralIsogeny D.morph) :
    ∃ T : D.group.Torus (Fintype.card (Node d)), ∀ t,
      (Hull.incl _).point (D.morph.point (T.τ t)) =
        scTorusMap d K (t ∘ Fintype.equivFin (Node d)) := by
  let := D.finiteType
  let e := Fintype.equivFin (Node d)
  let r := Fintype.card (Node d)
  let v : TorusPoints K r →* q.X :=
    { toFun := fun t => q.torusX (t ∘ e)
      map_one' := map_one q.torusX
      map_mul' := fun t u => map_mul q.torusX (t ∘ e) (u ∘ e) }
  obtain ⟨s,hs⟩ := sc_lift red d hπ
  have he : s.hom K = D.point.comp v := by
    apply MonoidHom.ext
    apply ground_torus_rigid hπ
    intro t
    apply Hull.point_inj
    rw [hs,MonoidHom.comp_apply,D.point_morph]
    exact (h.above (t ∘ e)).symm
  have hc (j : Fin r) : ∃ a : D.ring, ∀ t, (s.hom K t).eval a = (t j : K) := by
    refine ⟨D.group.σ (D.minor (e.symm j)),fun t => ?_⟩
    rw [← Point.inv_eval,← map_inv,he,MonoidHom.comp_apply,D.point_minor]
    change D.c _ (q.torusX (t⁻¹ ∘ e)) = _
    rw [h.value,Function.comp_apply,e.apply_symm_apply,Pi.inv_apply,inv_inv]
  exact ⟨Torus.ofCoordinates (s.hom K) s.regular hc,hs⟩

end Principal
end
end PhaseTwo.DerivedCover

