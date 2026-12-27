import PhaseTwo.RepDCompose
import PhaseTwo.DerivedCoverDef

/-!
# Simple connectivity from a lift of the simple coroot basis

Lift through any further central isogeny. Divisibility forces the two
homomorphisms on torus points over the derived group to agree. The
new cover therefore splits on a maximal torus, hence is an isomorphism.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived
open scoped commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 910000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {Y : AffineGroup K B}
    {ρ : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

variable [IsAlgClosed K]

theorem ground_torus_rigid {H : AffineGroup K A} {π : Y.Hom H} (hπ : CentralIsogeny π)
    {r : ℕ} (v w : TorusPoints K r →* Y.Point K)
    (he : ∀ t, π.point (v t) = π.point (w t)) (t : TorusPoints K r) : v t = w t := by
  let C := (π.point (R := K)).ker
  let : Finite C := hπ.ker_finite
  obtain ⟨s,rfl⟩ := Torus.root_exists t (Nat.card_pos (α := C))
  have hc : v s * (w s)⁻¹ ∈ C := MonoidHom.mem_ker.mpr
    (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have hz : (v s * (w s)⁻¹) ^ Nat.card C = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_,hc⟩ : C)))
  have hm : Commute (v s * (w s)⁻¹) (w s) :=
    (Subgroup.mem_center_iff.mp (hπ.central K _ hc) _).symm
  have h := hm.mul_pow (Nat.card C)
  rw [inv_mul_cancel_right,hz,one_mul] at h
  rw [map_pow,map_pow,h]

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B] [CharP K 2]

theorem simply_of_lift (red : G.Reductive) (d : F.Data) (redY : Y.Reductive)
    (hρ : CentralIsogeny ρ) (T : Y.Torus (Fintype.card (Node d))) (hT : T.Maximal)
    (ht : ∀ t, (Hull.incl _).point (ρ.point (T.τ t)) =
      scTorusMap d K (t ∘ Fintype.equivFin (Node d))) :
    _root_.PhaseTwo.DerivedCover.SimplyConnected Y := by
  intro U _ _ _ Z π redZ hπ
  obtain ⟨s,hs⟩ := sc_lift red d (central_comp redZ hρ hπ)
  apply split_isogeny redZ redY hπ hT s
  apply ground_torus_rigid hρ (π.point.comp (s.hom K)) T.τ
  intro t
  apply Hull.point_inj
  exact (hs t).trans (ht t).symm

end PhaseTwo.Rep
