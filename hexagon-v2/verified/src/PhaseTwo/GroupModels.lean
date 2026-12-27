import PhaseTwo.ChartCount

/-!
# The group row in the first column of the local models corollary

Every involutive normalizer admits this chart. It is not necessary
to assume that the corresponding Bruhat cell contains an open Borel
orbit. The mark on the residual involution variety is the identity.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit
variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

theorem normalizer_model (red : G.Reductive) (d : F.Data) (h : Anti F w n hs)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    let T := subtorus F.T hs
    let J := transverse T
    let Q := quotientGroup (Hull.separating J) (inner_central T)
    ModelAt (involutionEval n hi) (Multiplicity.origin (atIdentity Q) (p_w d w + r_w w)) := by
  intro T J Q
  obtain ⟨redN,_,_,θ,hθ,hf⟩ := h.realize red d hn hi
  obtain ⟨a⟩ := frame_exists (inner T)
  obtain ⟨l⟩ := coordinates a (baseI (Hull.separating J) (inner_central T)) (movedOrbits d w)
  have he := (invol_iff n).mp hi
  obtain ⟨u,hu⟩ := complement red d h hn he
  obtain ⟨φ,_,hm,hφ⟩ := full_piece redN hi hθ hf hu l
  refine count_model (ι := movedOrbits d w) (r := s) ?_
    (count h (weyl_of_normalizer red d hn he))
  exact ⟨_,_,φ,mark_embed (baseI_origin (Hull.separating J) (inner_central T)),hm,hφ⟩

theorem group_models (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
      let T := subtorus F.T hs
      let J := transverse T
      let N := Hull.scheme J
      let Q := quotientGroup (Hull.separating J) (inner_central T)
      Anti F w n hs ∧ N.Reductive ∧ IsLevi (Hull.incl J) ∧
      Algebra.FiniteType K (N.rightInvariants (inner T).τ.range) ∧ Q.Reductive ∧
      ModelAt (involutionEval n hi) (Multiplicity.origin (atIdentity Q) (p_w d w + r_w w)) ∧
      ∃ θ : N.Hom N, (Hull.incl J).comp θ = (conjugate n).comp (Hull.incl J) ∧
        ∃ h : Factors (fixed θ) (inner T) θ, (Hull.scheme (fixed θ)).Reductive ∧
          CentralIsogeny (h.map (Hull.separating J)) := by
  obtain ⟨s,π,hs,h⟩ := anti_exists hn ((invol_iff n).mp hi)
  obtain ⟨redN,hJ,_,θ,hθ,hf⟩ := h.realize red d hn hi
  exact ⟨s,π,hs,h,redN,hJ,hf.target_finite redN,hf.target redN,normalizer_model red d h hn hi,
    θ,hθ,hf,hf.source redN,hf.central_isogeny redN⟩

end
end PhaseTwo.Chart
