import PhaseTwo.ManuscriptOrbitLieCriterion

/-!
# The scheme fiber of an orbit point

If two test points agree after projection their squared coordinates
agree. Thus the open orbit charts covering one point also cover the
other. A faithfully flat lift then reduces the stabilizer assertion
to the conjugator calculation.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open _root_.PhaseTwo.ManuscriptOrbit.Translation (quotientIncl quotient_iff
  quotientIncl_iff quotientIncl_injective)
open _root_.PhaseTwo.Span

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] in
theorem square_cover {p p' : B →ₐ[K] R} {U : Set B}
    (h : OrbitOpen.Covers p U) (he : ∀ b, p b ^ 2 = p' b ^ 2) : OrbitOpen.Covers p' U := by
  unfold OrbitOpen.Covers at h ⊢
  let I := Ideal.span (p' '' U)
  have hi : Ideal.span (p '' U) ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    refine ⟨2,?_⟩
    rw [he]
    exact Ideal.pow_mem_of_mem I (show p' b ∈ I from Ideal.subset_span ⟨b,hb,rfl⟩) 2 (by decide)
  rw [h] at hi
  obtain ⟨n,hn⟩ := hi (show (1 : R) ∈ (⊤ : Ideal R) from Submodule.mem_top)
  rw [one_pow] at hn
  exact I.eq_top_iff_one.mpr hn

def atMark (redY : Y.Reductive) (y : Null Y) (R : Type) [CommRing R] [Algebra K R] :
    ordinary redY y →ₐ[K] R :=
  (1 : Y.Point R).eval.comp (ordinary redY y).val

theorem lift_mark (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (he : lieImage π y = x) (p : ordinary redY y →ₐ[K] R)
    (hp : p.comp (projection red redY he) = (atMark redY y R).comp (projection red redY he)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (u : R →ₐ[K] S) (g : Y.Point S),
      Function.Injective u ∧ u.comp (p.comp (pull redY y).rangeRestrict) = pos redY y g := by
  let := redY.domain
  let : Algebra.FiniteType K Y.Cone := Algebra.FiniteType.of_surjective _ Y.polyD.restrict_surjective
  let : Algebra.FiniteType K (Coord y.property) :=
    Algebra.FiniteType.of_surjective _ (quotient_surjective y.property)
  let i := (closureAction redY.smooth y.property).orbitAt (atRep y.property)
  have hi : Function.Injective i := (cone_model redY.smooth y.property).inj
  have hc := orbit_cover _ _ redY hi
  have hp' : (p.comp (pull redY y).rangeRestrict).comp π.pullN =
      ((atMark redY y R).comp (pull redY y).rangeRestrict).comp π.pullN := by
    rw [← projected_point red redY he,← projected_point red redY he,hp]
  have hs (b : Coord y.property) :
      ((1 : Y.Point R).eval.comp i) b ^ 2 = (p.comp (identify redY y).toAlgHom) b ^ 2 := by
    obtain ⟨z,rfl⟩ := quotient_surjective y.property b
    obtain ⟨c,hc'⟩ := ManuscriptLate.ConeDescent.squares redY hπ z
    change π.pullN c = z^2 at hc'
    rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,identify_restrict]
    rw [show i (quotient y.property z) = pull redY y z from pulled_lie redY y z]
    change (atMark redY y R) ((pull redY y).rangeRestrict z) ^ 2 =
      p ((pull redY y).rangeRestrict z) ^ 2
    have h := DFunLike.congr_fun hp' c
    simp only [AlgHom.comp_apply,hc',map_pow] at h
    exact h.symm
  obtain ⟨S,_,_,u,v,hu,hv⟩ := (lifts_iff hi hc _).mpr
    (square_cover (hc.comp (1 : Y.Point R).eval) hs)
  refine ⟨S,_,_,u,⟨v⟩,hu.injective,AlgHom.ext fun b => ?_⟩
  have eq := DFunLike.congr_fun hv (quotient y.property b)
  rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,identify_restrict,
    AlgHom.comp_apply,show i (quotient y.property b) = pull redY y b from pulled_lie redY y b] at eq
  exact eq

end PhaseTwo.ManuscriptOrbit.LieTranslation
