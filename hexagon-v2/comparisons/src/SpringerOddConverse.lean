import SpringerCoverComparison
import SpringerOddRealization
import PhaseTwo.DerivedCoverRootKernel
import PhaseTwo.RepDSimply

/-!
# Categorical simple connectivity forces a coroot basis in odd characteristic

We apply the central-isogeny test to the constructed realization. The
generic point of the diagonalizable kernel detects even the nonreduced
part. No conclusion about a lattice index is drawn from field points alone.
-/
noncomputable section
namespace SpringerOddConverse
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptDetect
open SpringerCoverComparison SplitMap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 120000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}
    {F : G.Flag} {d : F.Data} {p : ℕ}

abbrev size (d : F.Data) := Fintype.card (Node d)

def tupleMap (d : F.Data) (R : Type) [CommRing R] :
    (Fin (size d) → Rˣ) →* (Node d → Rˣ) where
  toFun t := t ∘ Fintype.equivFin (Node d)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem tuple_onto (d : F.Data) (R : Type) [CommRing R] : Function.Surjective (tupleMap d R) := by
  let e := Fintype.equivFin (Node d)
  exact fun z => ⟨z ∘ e.symm,funext fun i => congrArg z (e.symm_apply_apply i)⟩

variable [IsAlgClosed K]

def corootSplit (d : F.Data) : G.SplitMap (size d) where
  hom R _ _ := (scTorusMap d R).comp (tupleMap d R)
  natural := by
    intro R S _ _ _ _ f t
    exact scTorusMap_natural f (tupleMap d R t)

theorem generic_coroot (P : Pins d) :
    (corootSplit d).hom (Laurent K (size d)) (universal K (size d)) ∈
      _root_.commutator (G.Point (Laurent K (size d))) := by
  let R := Laurent K (size d)
  let z := tupleMap d R (universal K (size d))
  have he : corootProduct d R z = ∏ i : Node d, (fun j => z i ^ d.coroot i.val j) := by
    funext j
    rw [Finset.prod_apply]
    rfl
  change F.T.splitMap.hom R (corootProduct d R z) ∈ _
  rw [he]
  change _ ∈ (_root_.commutator (G.Point R)).comap (F.T.splitMap.hom R)
  exact Subgroup.prod_mem _ (fun i _ => pin_word (P _ (node_root i)) (node_root i) (z i))

theorem lift (P : Pins d) (hπ : CentralIsogeny π) :
    ∃ s : Y.SplitMap (size d), ∀ (R : Type) [CommRing R] [Algebra K R] (t : Fin (size d) → Rˣ),
      π.point (s.hom R t) = scTorusMap d R (tupleMap d R t) :=
  CoverAscent.lift_torus hπ _ (generic_coroot P)

/-- The abstract torus becomes a closed immersion. Its lifted group
morphism is forced by uniqueness over the finite central kernel. -/
theorem closed_lift (P : Pins d) (hπ : CentralIsogeny π) (v : (Node d → Kˣ) →* Y.Point K)
    (u : Node d → B) (hv : ∀ z, π.point (v z) = scTorusMap d K z)
    (hu : ∀ i z, (v z).eval (u i) = (z i : K)) :
    ∃ T : Y.Torus (size d), ∀ (R : Type) [CommRing R] [Algebra K R] (t : Fin (size d) → Rˣ),
      π.point (T.splitMap.hom R t) = scTorusMap d R (tupleMap d R t) := by
  obtain ⟨s,hs⟩ := lift P hπ
  have he : s.hom K = v.comp (tupleMap d K) := by
    apply MonoidHom.ext
    apply ground_torus_rigid hπ
    exact fun t => (hs K t).trans (hv _).symm
  let e := Fintype.equivFin (Node d)
  have hc (j : Fin (size d)) : ∃ a : B, ∀ t, (s.hom K t).eval a = (t j : K) := by
    refine ⟨u (e.symm j),fun t => ?_⟩
    rw [he,MonoidHom.comp_apply,hu]
    exact congrArg (fun i => (t i : K)) (e.apply_symm_apply j)
  let T := Torus.ofCoordinates (s.hom K) s.regular hc
  have ht : T.splitMap = s := SplitMap.ext fun t => DFunLike.congr_fun T.splitMap_ground t
  exact ⟨T,by rw [ht]; exact hs⟩

/-- Test on the *universal* algebra of the kernel, so p-torsion is retained. -/
theorem surjective_of_generic
    (hk : ∀ z : Node d → (KernelAlgebra d)ˣ, scTorusMap d (KernelAlgebra d) z = 1 → z = 1) :
    Function.Surjective (restriction d) := by
  let X := RootKernel.group d
  let e := RootKernel.points d (KernelAlgebra d)
  have ht : X.generic = 1 := by
    apply e.injective
    rw [map_one]
    exact Subtype.ext (hk _ (e X.generic).property)
  intro u
  change u ∈ (restriction d).range
  apply (Submodule.Quotient.mk_eq_zero _).mp
  let a : KernelChars d := Submodule.Quotient.mk u
  have he : (AddMonoidAlgebra.single a 1 : KernelAlgebra d) = 1 := by
    change X.generic.eval _ = _
    rw [ht,Point.one_eval]
    exact (congrArg (algebraMap K (KernelAlgebra d)) (RootKernel.counit a)).trans (map_one _)
  change (AddMonoidAlgebra.single a 1 : KernelAlgebra d) = AddMonoidAlgebra.single 0 1 at he
  change a = 0
  by_contra hn
  have he' := congrArg (fun f : KernelAlgebra d => f.coeff a) he
  simp [AddMonoidAlgebra.coeff_single,hn] at he'

theorem iso_coordinates (e : Y.Isomorphism G) (T : Y.Torus (size d))
    (ht : ∀ (R : Type) [CommRing R] [Algebra K R] (t : Fin (size d) → Rˣ),
      e.hom.point (T.splitMap.hom R t) = scTorusMap d R (tupleMap d R t)) :
    Function.Surjective (restriction d) := by
  apply surjective_of_generic
  intro z hz
  obtain ⟨t,rfl⟩ := tuple_onto d _ z
  rw [←ht] at hz
  have hs : T.splitMap.hom _ t = 1 := by rw [←e.inv_point (T.splitMap.hom _ t),hz,map_one]
  have he : t = 1 := T.splitMap_closed.1 _ (hs.trans (map_one _).symm)
  rw [he,map_one]

variable [Algebra.FiniteType K A] [Fact p.Prime] [CharP K p] [NeZero (2 : K)]

theorem based_isogeny (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom G), SmoothConnected Y ∧ CentralIsogeny π ∧
      ∃ T : Y.Torus (size d), ∀ (R : Type) [CommRing R] [Algebra K R] (t : Fin (size d) → Rˣ),
        π.point (T.splitMap.hom R t) = scTorusMap d R (tupleMap d R t) := by
  let := hs.domain p
  obtain ⟨P⟩ := g.pins
  obtain ⟨B,_,_,_,Y,π,hy,hπ,v,u,hv,hu⟩ := SpringerOddRealization.isogeny p hs g hp
  exact ⟨B,inferInstance,inferInstance,inferInstance,Y,π,hy,hπ,closed_lift P hπ v u hv hu⟩

/-- The converse uses the actual construction. It suffices to test
sources satisfying the same geometric radical condition at p. -/
theorem converse (hs : SmoothConnected G) (rad : Radical p G) (d : F.Data)
    (hp : _root_.commutator (G.Point K) = ⊤)
    (hc : ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
      ⦃Z : AffineGroup K U⦄ (ρ : Z.Hom G), SmoothConnected Z → Radical p Z → CentralIsogeny ρ →
        ∃ e : Z.Isomorphism G, e.hom = ρ) : CorootBasis d := by
  let := hs.domain p
  have g := ManuscriptBound.geometry p hs d (CrossSection.self p hs F)
  obtain ⟨B,_,_,_,Y,π,hy,hπ,T,hT⟩ := based_isogeny p hs g hp
  obtain ⟨e,he⟩ := hc π hy (radical_up rad hπ) hπ
  rw [←he] at hT
  exact corootBasis_iff.mpr ⟨SpringerDerivedTorus.restriction_injective g hp,iso_coordinates e T hT⟩

theorem equivalence (hs : SmoothConnected G) (rad : Radical p G)
    (hp : _root_.commutator (G.Point K) = ⊤) (d : F.Data) :
    CorootBasis d ↔
      ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
        ⦃Z : AffineGroup K U⦄ (ρ : Z.Hom G), SmoothConnected Z → CentralIsogeny ρ →
          ∃ e : Z.Isomorphism G, e.hom = ρ := by
  constructor
  · intro hb U _ _ _ Z ρ hz hρ
    exact central_isomorphism hs rad hb hz hρ
  intro hc
  apply converse hs rad d hp
  intro U _ _ _ Z ρ hz _ hρ
  exact hc ρ hz hρ

#print axioms generic_coroot
#print axioms closed_lift
#print axioms surjective_of_generic
#print axioms based_isogeny
#print axioms converse
#print axioms equivalence

end SpringerOddConverse
