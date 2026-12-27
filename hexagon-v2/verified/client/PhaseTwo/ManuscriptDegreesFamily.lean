import PhaseTwo.ManuscriptDegreesCanonical

/-! # Generic regular sequences for an orbit closure -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

open CharTwo.AffineGroup.AlgebraAction CharTwo.Lattice
open CharTwo.Vertex.Transfer CharTwo.AstraSprint.Orbit
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareOrbits
variable {K A S : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)
  {Y : G.AlgebraAction S} {y : S →ₐ[K] K} {H : ℤ → S → Prop} 

def General (GS : Grading (algebraMap K S) H) (Y : G.AlgebraAction S)
    (L : Grading (algebraMap K Y.firstInvariants) (fun q z => H q z.val)) : Prop :=
  let HR := fun q (z : Y.firstInvariants) => H q z.val
  let m := D_J d J
  let a := (d.degree (deltaFace d J)).toNat
  (∃ ω : Canonical.Omega L.indexed m (d.degree (deltaFace d J)), Canonical.Generates ω) ∧
  ∃ (σ : Type) (_ : Fintype σ) (ι : Type) (_ : Fintype ι)
    (e : Module.Basis ι K (σ → GS.part 1)) (f : MvPolynomial ι K),
    Fintype.card σ = m ∧
    (∃ v : σ → GS.part 1, aeval (e.repr v) f = (1 : K)) ∧
    ∀ v : σ → GS.part 1, aeval (e.repr v) f ≠ (0 : K) →
      Normalized (GS.part 1) (fun i => (v i).val) ∧
      ∃ x : σ → Y.firstInvariants, (∀ i, (x i).val = (v i).val ^ 2) ∧
        System K HR 2 x ∧ Regular.Chain x ∅ ∧ PairingAt K x HR (2*m-a) ∧
        IsArtinianRing (↥Y.firstInvariants ⧸ generated x Finset.univ) ∧
        Gorenstein (↥Y.firstInvariants ⧸ generated x Finset.univ) ∧
        (∀ z, Socle (generated x Finset.univ) HR z ↔
          Ideal.Quotient.mk (generated x Finset.univ) z ∈ FreeBasis.quotPart L x (2*m-a : ℕ)) ∧
        Module.finrank K (FreeBasis.quotPart L x (2*m-a : ℕ)) = 1

theorem general_of_row [Algebra.FiniteType K S]
    (red : G.Reductive) (hJ : OppositionStable d J)
    (GS : Grading (algebraMap K S) H) (hStd : StandardGraded K GS)
    (L : Grading (algebraMap K Y.firstInvariants) (fun q z => H q z.val))
    (T : Transfer.Split K (faceDegreePart d J)
      (fun q (x : Untwist K Y.firstInvariants) => H q x.val.val))
    (row : Y.OrbitRow y (AlgHom.id K Y.firstInvariants) F (D_J d J)) :
    Numerator d J red Y y GS L ∧ General d J GS Y L := by
  let _ := row.domain
  let R := ↥Y.firstInvariants
  let HR := fun q (x : R) => H q x.val
  have hnum := numerator_of_row red hJ GS hStd L T row
  refine ⟨hnum,canonical_original d J red hJ L T,?_⟩
  obtain ⟨σ,hσ,ℓ,_,hcard,hℓ,_⟩ := hnum.2.1
  let : Module.Finite K (GS.part 1) := piece_finite GS hStd 1
  let e := Module.finBasis K (σ → GS.part 1)
  obtain ⟨f,hf,hg⟩ := open_family GS hStd hℓ e
  refine ⟨σ,hσ,_,inferInstance,e,f,hcard,⟨_,hf⟩,?_⟩
  intro v hv
  have hv' := hg v hv
  obtain ⟨x,hx,hs⟩ := square_system GS (HR := HR) Y.firstInvariants.val
    Subtype.val_injective (fun _ _ => Iff.rfl) row.contains_squares hv'
  refine ⟨hv',x,hx,hs,?_⟩
  have hc : Connected K HR := by
    intro x hx
    obtain ⟨c,hc⟩ := hStd.connected _ hx
    exact ⟨c,Subtype.ext hc⟩
  obtain ⟨k,b,N,hk,hb,σ₀,B,hσ₀,hB,w,r₀,g₀,P,hcard₀,hτ,hdeg⟩ :=
    filtered_face_rescaled_presentation d J red hJ L.untwist T
  have PR : Presentation K (rescalePart HR k) (k * b) (fun j => k * w j)
      (Untwist.val ∘ r₀) (Untwist.val ∘ g₀) := Free.Presentation.original P
  rw [← hcard₀] at hdeg
  obtain ⟨_,hch,_,hp,B',hB',w',g',_,_,hquot,_,_,htop,_⟩ :=
    poincare_of_rescaled_presentation L hc hk hb PR hτ hdeg hs
  rw [hcard] at hp htop
  obtain ⟨ha,hg⟩ := artinian_gorenstein hs hp
  exact ⟨hch,hp,ha,hg,socle_degree L hc hp,(hquot _).symm.trans htop⟩

end Generic

end
end PhaseTwo.ManuscriptDegrees
