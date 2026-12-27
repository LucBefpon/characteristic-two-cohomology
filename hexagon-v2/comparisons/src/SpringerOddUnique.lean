import SpringerGeometricConstruction
import PhaseTwo.CoverTwistLift

/-!
# Uniqueness of the geometric central cover away from characteristic two

The source groups inherit the p-radical condition from the target via
their isogenies. Both projections of the connected reduced common cover
are isomorphisms. This gives the input to the release's twist construction.
-/
noncomputable section
namespace SpringerOddUnique
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptDetect _root_.PhaseTwo.Cover
open SpringerCoverComparison
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {Y : AffineGroup K B}
    {Z : AffineGroup K C} {π : Y.Hom G} {ρ : Z.Hom G}
    {F : G.Flag} {d : F.Data} {p : ℕ}

theorem no_finite [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] (g : Geometry d) :
    NoFiniteImage (G.Point K) := by
  intro M _ _ f x
  have ht : F.T.τ.range ≤ f.ker := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := F.T.pow_surjective (Nat.card_pos (α := M)) hy
    rw [MonoidHom.mem_ker,map_pow]
    exact pow_card_eq_one'
  exact Bruhat.generate g f.ker ht (fun a ha q s =>
    parameter_zero q (d.signedRoot_ne ⟨a,ha⟩) f ht s) x

theorem neutral_onto [Algebra.FiniteType K B] (hn : NoFiniteImage (G.Point K))
    (H : Subgroup (Y.Point K)) (hH : Y.Closed (H : Set (Y.Point K)))
    (f : Y.Hom G) (hs : ∀ x : G.Point K, ∃ y ∈ H, f.point y = x) :
    Function.Surjective ((f.comp (Hull.incl (neutral H))).point (R := K)) := by
  let P := ((f.comp (Hull.incl (neutral H))).point (R := K)).range
  obtain ⟨n,g,_,hc⟩ := closed_finite_cosets hH
  have hr : Function.Surjective (fun i => (QuotientGroup.mk (f.point (g i)) : G.Point K ⧸ P)) := by
    intro w
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨y,hy,rfl⟩ := hs x
    obtain ⟨i,z,hz,rfl⟩ := hc y hy
    have h : f.point z ∈ P := ⟨Hull.member _ hz,rfl⟩
    rw [map_mul]
    exact ⟨i,(QuotientGroup.mk_mul_of_mem (f.point (g i)) h).symm⟩
  let := Finite.of_surjective _ hr
  exact MonoidHom.range_eq_top.mp (no_finite_index hn P)

variable [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
attribute [local instance] tensor_finiteType

theorem projections (rad : Radical p G) (hπ : SchemeCover π) (hρ : SchemeCover ρ) :
    CentralIsogeny (left π ρ) ∧ CentralIsogeny (right π ρ) := by
  let hy : SmoothConnected Y := ⟨hπ.reductive.smooth,hπ.reductive.connected⟩
  let hz : SmoothConnected Z := ⟨hρ.reductive.smooth,hρ.reductive.connected⟩
  let := hy.domain p
  let := hz.domain p
  let := Hull.domain (component π ρ) (neutral_connected _)
  obtain ⟨_,_,gy⟩ := ManuscriptOpposition.geometry hy (radical_up rad hπ.isogeny)
  obtain ⟨_,_,gz⟩ := ManuscriptOpposition.geometry hz (radical_up rad hρ.isogeny)
  have sl : Function.Surjective ((left π ρ).point (R := K)) := by
    apply neutral_onto (no_finite gy) _ (closed_equal _ _)
    intro x
    obtain ⟨y,e⟩ := hρ.isogeny.point_surjective (π.point x)
    obtain ⟨t,ht,hx,_⟩ := exists_pair _ _ e.symm
    exact ⟨t,ht,hx⟩
  have sr : Function.Surjective ((right π ρ).point (R := K)) := by
    apply neutral_onto (no_finite gz) _ (closed_equal _ _)
    intro y
    obtain ⟨x,e⟩ := hπ.isogeny.point_surjective (ρ.point y)
    obtain ⟨t,ht,_,hy⟩ := exists_pair _ _ e
    exact ⟨t,ht,hy⟩
  exact ⟨⟨left_finite hρ.isogeny,SpringerSmoothMaps.faithful Y.separating_of_reduced sl,
      fun _ _ _ => kernel_central (square π ρ) hρ.isogeny (fun {_} _ _ {_ _} => joint π ρ)⟩,
    ⟨right_finite hπ.isogeny,SpringerSmoothMaps.faithful Z.separating_of_reduced sr,
      fun _ _ _ => kernel_central (square π ρ).symm hπ.isogeny
        (fun {_} _ _ {_ _} h k => joint π ρ k h)⟩⟩

theorem compare (ho : p ≠ 2) (rad : Radical p G) (hπ : SchemeCover π) (hρ : SchemeCover ρ) :
    ∃ e : Y.Isomorphism Z, ρ.comp e.hom = π := by
  let := Hull.domain (component π ρ) (neutral_connected _)
  have hc := SpringerLegacyRadical.reductive ho
    (SpringerSmoothMaps.smooth_connected p (Hull.scheme (component π ρ)))
  obtain ⟨hl,hr⟩ := projections rad hπ hρ
  obtain ⟨e,he⟩ := hπ.simply (left π ρ) hc hl
  obtain ⟨f,hf⟩ := hρ.simply (right π ρ) hc hr
  refine ⟨⟨f.hom.comp e.inv,e.hom.comp f.inv,?_,?_⟩,?_⟩
  · change e.hom.comp ((f.inv.comp f.hom).comp e.inv) = _
    rw [f.left]
    exact e.right
  · change f.hom.comp ((e.inv.comp e.hom).comp f.inv) = _
    rw [e.left]
    exact f.right
  change (ρ.comp f.hom).comp e.inv = π
  rw [hf,←square,←he]
  change π.comp (e.hom.comp e.inv) = π
  rw [e.right]
  rfl

omit [Algebra.FiniteType K C] in
theorem lifts {k R : Type} [Field k] [Algebra k K] [CommRing R] [Algebra k R]
    [Algebra k B] [IsScalarTower k K B] {H : AffineGroup k R} {f : Y.Hom (H.extendField K)}
    (ho : p ≠ 2) (rad : Radical p (H.extendField K)) (hf : SchemeCover f) (σ : K ≃ₐ[k] K) :
    Nonempty (CoverTwist.Lift f σ) :=
  CoverTwist.exists_lift hf (fun _ hg => compare ho rad hf hg) σ

#print axioms no_finite
#print axioms projections
#print axioms compare
#print axioms lifts
end SpringerOddUnique
