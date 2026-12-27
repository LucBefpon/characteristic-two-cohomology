import PhaseTwo.LoopChamber
import PhaseTwo.ParityLevi

/-!
# Obstructions to contraction in the ambient group

The torus test and the threefold test both apply to every actual Levi,
even when only an intervening variety over G admits a contraction.
This covers the setting of a lift from Levi involutions to a normalized
orbit closure.
-/
namespace PhaseTwo.Loop
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Splitting CharTwo.PhaseTwo.AC
open CharTwo.AstraSprint.Levi CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B}
    {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {μ : F.Y}

open CharTwo.ExtensionA204.ChowObstruction

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem saturated_of_levi_contraction (red : G.Reductive) (redL : L.Reductive)
    (law : Minor.Law G) (hι : IsLevi ι)
    {S : Type} [CommRing S] [Algebra K S] (i : A →ₐ[K] S) (j : S →ₐ[K] L.Involutions)
    (hj : j.comp i = (Inversion.restrict L.σ).comp ι.pull)
    (hc : A1Contractible K S) (dL : FL.Data) : SimpleSaturated dL := by
  obtain ⟨F,d,e,μ,hp⟩ := standard_face red redL hι dL
  exact saturated_of_face_contraction red redL law hp i j hj hc

theorem no_test_of_levi_contraction (red : G.Reductive) (redL : L.Reductive)
    (hι : IsLevi ι) {S : Type} [CommRing S] [Algebra K S]
    (i : A →ₐ[K] S) (j : S →ₐ[K] L.Involutions)
    (hj : j.comp i = (Inversion.restrict L.σ).comp ι.pull)
    (hc : A1Contractible K S) : ¬ Nonempty (Parity.RationalTest L) := by
  rintro ⟨h⟩
  obtain ⟨h',hx⟩ := h.extend_levis redL red hι
  let : CharP (Parity.Imperfect K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (Parity.Imperfect K)).injective 2
  let := Parity.three_reduced (Parity.parameter K 0) (Parity.parameter K 1)
  let q := L.involutionPoints.symm ⟨h.x,h.involution⟩
  have he : (q.comp j).comp i = h'.x.eval := by
    change q.comp (j.comp i) = _
    rw [hx,hj]
    rfl
  exact Parity.rational_blocks_contraction h' i (q.comp j) he hc

theorem saturated_of_stable_iso (red : G.Reductive) (law : Minor.Law G)
    (hi : StableAbstractVarietyIso K G) (d : F.Data) : SimpleSaturated d :=
  saturated_of_contraction red law (stableAbstractVarietyIso_implies_a1Contractible G hi) d

theorem saturated_of_iso (red : G.Reductive) (law : Minor.Law G)
    (hi : AbstractVarietyIso K G) (d : F.Data) : SimpleSaturated d :=
  saturated_of_contraction red law (abstractVarietyIso_implies_a1Contractible G hi) d

end
end PhaseTwo.Loop
