import PhaseTwo.ManuscriptOrbitModelsAmbient
import PhaseTwo.ManuscriptOrbitMatch
import PhaseTwo.GroupModels
import PhaseTwo.EtaleNeighborhoodModel

/-!
# Corollary 9.1 for the two varieties, at the specified involution

The group chart gives the reduced tangent cone with the prescribed
residual group. The corresponding Lie tangent cone is reduced. Since
the Lie germ admits a conical étale model, it admits this residual
product itself as a pointed étale model.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}

open _root_.PhaseTwo.EtaleNeighborhood CharTwo.Extension.Splitting

variable [Algebra.FiniteType K B] {Q : AffineGroup K B} {i : ℕ}

def Ordinary (t : G.Involutions →ₐ[K] K) (l : G.Cone →ₐ[K] K)
    (Q : AffineGroup K B) (i : ℕ) : Prop :=
  SchemeModelAt t (origin (atIdentity Q) i) ∧ SchemeModelAt l (origin (atZero Q) i) ∧
  finrank K (tangentSpace t) = finrank K (tangentSpace l) ∧
  IsReduced (Multiplicity.Tangent (RingHom.ker l)) ∧
  Nonempty (reducedAt t ≃ₐ[K] MvPolynomial (Fin i) Q.Cone) ∧
  ∃ e : Multiplicity.Tangent (RingHom.ker l) ≃ₐ[K] MvPolynomial (Fin i) Q.Cone,
    Augmentation ((origin (atZero Q) i).comp e.toAlgHom)

theorem ordinary (red : G.Reductive) (redQ : Q.Reductive) (hi : n^2 = 1)
    (hc : IsConj (expPoint red b).val n)
    (hm : ModelAt (involutionEval n hi) (origin (atIdentity Q) i)) :
    Ordinary (G := G) (involutionEval n hi) (coneEval b.val b.property) Q i := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K Q.Cone := Algebra.FiniteType.of_surjective _ Q.polyD.restrict_surjective
  let : Algebra.FiniteType K Q.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective Q.σ)
  let := poly_type K (Fin i) Q.Involutions
  let := poly_type K (Fin i) Q.Cone
  obtain ⟨hm',ht,he⟩ := ambient red b hi hc
  obtain ⟨h₀,hv⟩ := at_zero redQ
  have hy := h₀.affine i
  have hl := hm'.via_reduction hy ht hm (hv.affine i)
  obtain ⟨e,h⟩ := hy
  obtain ⟨f,hf⟩ := equivalent_local hl.localIso
  obtain ⟨u,hu⟩ := ht
  exact ⟨scheme_iff.mpr hm,scheme_iff.mpr hl,he.dimension,hu.reduced,
    ⟨hu.iso.trans (f.trans e)⟩,f.trans e,h.comp hf⟩

theorem cascade_conj (red : G.Reductive) (redL : Q.Reductive) {ι : Q.Hom G}
    (hι : IsLevi ι) {D : Q.Flag} {dL : D.Data} {e : D.P ≃ₗ[ℤ] F.P}
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (r : dL.CascadeParameters) :
    let x := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
    IsConj (expPoint red x).val n := by
  intro x
  obtain ⟨g,_,hg⟩ := match_levi red redL hι h hn hi r
  have hx : tr x g = psiPoint red ⟨n,hi⟩ := Subtype.ext hg
  refine isConj_iff.mpr ⟨g,?_⟩
  refine (expPoint_equivariant red g x).symm.trans ?_
  change (expPoint red (tr x g)).val = n
  rw [hx,expPoint_psiPoint]

theorem ordinary_models (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
      let T := subtorus F.T hs
      let J := transverse T
      let Q := quotientGroup (Hull.separating J) (inner_central T)
      Anti F w n hs ∧
      ∃ _ : Algebra.FiniteType K ((Hull.scheme J).rightInvariants (inner T).τ.range),
        Q.Reductive ∧ ∀ b : Null G, IsConj (expPoint red b).val n →
          Ordinary (G := G) (involutionEval n hi) (coneEval b.val b.property) Q (p_w d w + r_w w) := by
  obtain ⟨s,π,hs,h,_,_,ft,redQ,hm,_⟩ := group_models red d hn hi
  exact ⟨s,π,hs,h,ft,redQ,fun _ hc => ordinary red redQ hi hc hm⟩

end PhaseTwo.ManuscriptOrbit.Models
