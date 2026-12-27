import PhaseTwo.ManuscriptVolumeCoordinateDual
import PhaseTwo.ManuscriptVolumeRootDual

/-!
# Polynomial parameters lifted from the Cartan face
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Vertex.Free CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension2C.PoincareOrbits CharTwo.Extension2C.PoincareAlgebra
open CharTwo.Extension CharTwo.Extension.FaceCartan
variable [CharP K 2] [Algebra.FiniteType K A]

theorem incl_finite (red : G.Reductive) (y : Null G)
    [Algebra.FiniteType K (lieRing red y)] : (incl red y).toRingHom.Finite := by
  let := (normal red y).target
  have ht := (cone_model red.smooth y.property).bounds red.smooth (cone_full red y)
  apply finite_of_squares _ (incl_inj red y)
  intro a
  obtain ⟨b,hb⟩ := (AlgHom.mem_range _).mp (ht.lower a.val a.property.1)
  exact ⟨b,Subtype.ext hb⟩

theorem parameters (red : G.Reductive) (y : Null G) (hj : OppositionStable d J)
    (hl : FaceConclusion.{0} red d J (lieAct red y) (lieU red y)) :
    ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → lieRing red y),
      Fintype.card σ = D_J d J ∧ System K (part red y) m r ∧
      Generator (twistB red y) r ((m:ℤ) * Fintype.card σ - d.degree (deltaFace d J)) := by
  let := coord_domain red y
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  have hx : (G.coneAction red.smooth).Equivariant (lieAct red y) (quotient y.property) :=
    (cone_model red.smooth y.property).equiv
  obtain ⟨_,⟨U⟩⟩ := face_split red hx (quotient_surjective y.property)
    (closure_homogeneous y.property (scalable red y.property)) u (lift_lie red d y) hj (hl.survives u)
  obtain ⟨k,m,N,hk,hm,σ,D,hσ,hD,w,r,g,P,hcard,⟨τ,hτ⟩,he⟩ :=
    filtered_face_rescaled_presentation d J red hj (grading red y).untwist U
  have Q : Presentation K (rescalePart (part red y) k) (k*m) (fun b => k*w b)
      (Untwist.val ∘ r) (Untwist.val ∘ g) := Free.Presentation.original P
  obtain ⟨hs,hd,_⟩ := reductive_root_hypotheses d red
  have hi := (deltaFace_mem_face hs hd (d.orderSectionData red).opposes hj).1
  have h₀ := d.degree_nonneg (faceToΛ d J ⟨_,hi⟩)
  change 0 ≤ d.degree (deltaFace d J) at h₀
  have h₁ := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at h₁
  rw [Int.toNat_of_nonneg h₀] at h₁
  have h₂ : (m:ℤ)*Fintype.card σ - d.degree (deltaFace d J) = N := by rw [hcard];omega
  refine ⟨m,σ,hσ,(Untwist.val ∘ r),hcard,?_⟩
  rw [h₂]
  exact parameter_dual (grading red y) (fun h c => twistB_part h c) hk hm Q hτ

end
end PhaseTwo.ManuscriptVolume
