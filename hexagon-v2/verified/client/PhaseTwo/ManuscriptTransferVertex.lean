import PhaseTwo.Multiplicity
import PhaseTwo.ManuscriptOrbitFaces

/-!
# Every proper stable ideal of the group closure vanishes at the identity

A geometric zero yields another orbit closure by equivariance. The
identity belongs to this closure, as witnessed by its tangent ring.
-/
namespace PhaseTwo.ManuscriptTransfer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}


open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Normalize

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem vertex (red : G.Reductive) (x : Null G) (I : Ideal (GroupCoord red x))
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (groupAction red x).act g a ∈ I)
    (u : GroupCoord red x) (hu : u ∈ I) (h : 1-u ∈ groupVertex red x) :
    1 ∈ I := by
  let := group_finite red x
  have ho : (1 : GroupCoord red x) ∈ I.radical := by
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro p hp
    obtain ⟨y,hy⟩ := ManuscriptOrbit.group_kernel_rep red (p.comp (groupRes red x))
    obtain ⟨a,ha⟩ := groupProjection_surj red x u
    have hmem : Inversion.restrict G.σ a ∈ groupIdeal red y := by
      rw [hy,orbitKernel_mem]
      intro g
      rw [AlgHom.comp_apply,← Equivariant.on_act (group_model red x).equiv]
      exact hp (hi g _ (ha.symm ▸ hu))
    have hz : groupProjection red y a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    obtain ⟨v,hv,_⟩ := group_origin red y
    have ha' : G.ε a = 0 := by
      rw [← hv,AlgHom.comp_apply,hz,map_zero]
    obtain ⟨w,hw,hker⟩ := group_origin red x
    have hu' : w u = 0 := by rw [← ha,← AlgHom.comp_apply,hw,ha']
    rw [← hker] at h
    have hz' : w (1-u) = 0 := h
    rw [map_sub,map_one,hu',sub_zero] at hz'
    exact (one_ne_zero hz').elim
  obtain ⟨n,hn⟩ := ho
  rwa [one_pow] at hn

end
end PhaseTwo.ManuscriptTransfer
