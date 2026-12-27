import PhaseTwo.RepDFinite
import PhaseTwo.RepDDescent

/-!
# The étale criterion for a finite flat covering of affine groups

The proof uses finite presentation and the unique lifting criterion.
The source and target need not be connected or smooth. For a central
isogeny, the algebra appearing here is the ordinary coordinate algebra
of its scheme-theoretic kernel.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open _root_.PhaseTwo.Etale CharTwo.PhaseTwo.AC

theorem isoKernel_finite (hπ : π.pull.toRingHom.Finite) : Module.Finite K (isoKernel π) := by
  let I := Ideal.map π.pull H.m
  let q := Ideal.Quotient.mkₐ K I
  let := π.pull.toAlgebra
  let : Module.Finite A B := hπ
  let : Module.Finite A (B ⧸ I) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ A I).toLinearMap (Ideal.Quotient.mkₐ_surjective A I)
  let := H.ε.toAlgebra
  let : IsScalarTower A K (B ⧸ I) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have hm : a - algebraMap K A (H.ε a) ∈ H.m := by
      change H.ε (a - algebraMap K A (H.ε a)) = 0
      rw [map_sub,H.ε.commutes,Algebra.algebraMap_self_apply,sub_self]
    have he : q (π.pull (a - algebraMap K A (H.ε a))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem π.pull hm)
    rw [map_sub,map_sub,π.pull.commutes,q.commutes] at he
    exact sub_eq_zero.mp he
  exact Module.Finite.of_restrictScalars_finite A K (B ⧸ I)

theorem covering_etale_iff [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (hf : OrbitOpen.Fppf π.pull.toRingHom) (hn : π.pull.toRingHom.Finite) :
    Certificate π.pull ↔ SplitFiniteEtale K (isoKernel π) := by
  let := isoKernel_finite (π := π) hn
  rw [← finite_lifts_iff_split,← kernel_lifting_iff]
  exact ⟨fun h => kernel_lifts_of_lifts h.lifts,fun h => Lifts.certificate (lifts_of_kernel hf h)⟩

theorem etale_iff_kernel [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] (hπ : CentralIsogeny π) :
    Certificate π.pull ↔ SplitFiniteEtale K (isoKernel π) :=
  covering_etale_iff (isogeny_fppf hπ) hπ.finite

end PhaseTwo.Rep
