import PhaseTwo.RepDTorsion
import CharTwo.VertexOrbitOpenFlatLocal

/-!
# Composition of central isogenies

For a point mapping into the center, the commutator on ground points is
a homomorphism to the finite central kernel. It vanishes on the derived
subgroup and on the divisible group of torus points. This suffices for
centrality over arbitrary test algebras.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open scoped commutatorElement
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived

theorem faithful_comp {C : Type} [CommRing C] (f : A →+* B) (g : B →+* C)
    (hf : OrbitOpen.FaithfullyFlat f) (hg : OrbitOpen.FaithfullyFlat g) :
    OrbitOpen.FaithfullyFlat (g.comp f) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨OrbitOpen.Flat.trans (R := A) (S := B) (T := C) hf.flat hg.flat,?_⟩
  intro M _ _ x y he
  exact hf.pure M (OrbitOpen.Pure.preimage (R := A) (S := B) (T := C) hg.pure he)

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K B]

theorem center_preimage (redL : L.Reductive) (hπ : CentralIsogeny π)
    {x : L.Point R} (hx : π.point x ∈ Subgroup.center (H.Point R)) :
    x ∈ Subgroup.center (L.Point R) := by
  let := redL.domain
  obtain ⟨F⟩ := flag_existence K L redL
  obtain ⟨d⟩ := F.data_exists redL
  obtain ⟨rank,hd⟩ := root_structure K L redL F d
  let p := rank.rootGroups hd
  let q := ground_difference hπ hx
  obtain ⟨n,hn,he⟩ := kernel_exponent redL hπ
  have ht : F.T.τ.range ≤ q.ker := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := F.T.pow_surjective hn ha
    change q (b^n) = 1
    rw [map_pow]
    apply he
    change π.point ⁅base R b,x⁆ = 1
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
      Subgroup.mem_center_iff.mp hx,mul_inv_cancel_right,mul_inv_cancel]
  have hbot : ⊤ ≤ q.ker := by
    rw [← torus_generate redL p,simple_eq redL p]
    exact sup_le ht (ground_difference_ker hπ hx)
  apply central_of_base (L.separating_of_smooth redL.smooth)
  intro g
  exact commutatorElement_eq_one_iff_mul_comm.mp (hbot (Subgroup.mem_top g))

theorem central_comp {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {ρ : L.Hom H} {π : H.Hom D} (redL : L.Reductive)
    (hπ : CentralIsogeny π) (hρ : CentralIsogeny ρ) : CentralIsogeny (π.comp ρ) := by
  refine ⟨RingHom.Finite.comp hρ.finite hπ.finite,
    faithful_comp π.pull.toRingHom ρ.pull.toRingHom hπ.faithful hρ.faithful,?_⟩
  intro R _ _ x hx
  exact center_preimage redL hρ (hπ.central R _ hx)

end PhaseTwo.Rep
