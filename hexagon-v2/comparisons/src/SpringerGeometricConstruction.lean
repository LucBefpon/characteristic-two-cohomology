import SpringerLegacyRadical
import PhaseTwo.RepDCompose
import PhaseTwo.ManuscriptPicardPerfect

/-!
# Construction over the algebraically closed field

A central isogeny above a perfect group can be composed with another one.
Lift the signed coroot torus through the composite. It splits the upper
isogeny on a maximal torus, which suffices by the scheme centralizer.
-/
noncomputable section
namespace SpringerGeometricConstruction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptDetect
open SpringerCoverComparison SpringerOddConverse
open scoped Classical commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 120000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom G} {ρ : Z.Hom Y} {F : G.Flag} {d : F.Data}
    {r p : ℕ}

/-- A central extension of a perfect group has no extra central lifts
that fail to commute over a nonreduced coefficient ring. -/
theorem central_preimage (sep : Y.separating) (hp : _root_.commutator (Y.Point K) = ⊤)
    (hπ : CentralIsogeny π) {y : Y.Point R} (hy : π.point y ∈ Subgroup.center (G.Point R)) :
    y ∈ Subgroup.center (Y.Point R) := by
  have h := ground_difference_ker hπ hy
  rw [hp] at h
  apply central_of_base sep
  intro x
  exact commutatorElement_eq_one_iff_mul_comm.mp (h (Subgroup.mem_top x))

theorem composite (sep : Z.separating) (hp : _root_.commutator (Z.Point K) = ⊤)
    (hπ : CentralIsogeny π) (hρ : CentralIsogeny ρ) : CentralIsogeny (π.comp ρ) := by
  refine ⟨RingHom.Finite.comp hρ.finite hπ.finite,
    faithful_comp π.pull.toRingHom ρ.pull.toRingHom hπ.faithful hρ.faithful,?_⟩
  intro R _ _ x hx
  exact central_preimage sep hp hρ (hπ.central R _ hx)

variable [IsAlgClosed K] [Fact p.Prime] [CharP K p]

theorem perfect_up [Algebra.FiniteType K B] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp : _root_.commutator (G.Point K) = ⊤) (hy : SmoothConnected Y) (hπ : CentralIsogeny π) :
    _root_.commutator (Y.Point K) = ⊤ := by
  let := hy.domain p
  exact FlagImage.perfect_finite π.point hπ.point_surjective hπ.ker_finite hp (hy.connected K)

variable [Algebra.FiniteType K A]

theorem maximal (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G) (g : Geometry d)
    (hp : _root_.commutator (G.Point K) = ⊤) (hπ : CentralIsogeny π) (T : Y.Torus (size d))
    (ht : ∀ t, π.point (T.τ t) = scTorusMap d K (tupleMap d K t)) : T.Maximal := by
  let := hs.domain p
  have hh (t : TorusPoints K F.rank) : ∃ u, π.point (T.τ u) = F.T.τ t := by
    obtain ⟨z,rfl⟩ := SpringerDerivedTorus.coroot_points g hp t
    obtain ⟨u,rfl⟩ := tuple_onto d K z
    exact ⟨u,by rw [ht,scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground]⟩
  intro l U hU
  refine le_antisymm ?_ hU
  intro x hx
  let C := (π.point (R := K)).ker
  let : Finite C := hπ.ker_finite
  obtain ⟨y,hy,rfl⟩ := U.pow_surjective (Nat.card_pos (α := C)) hx
  have hw : π.point y ∈ F.T.τ.range := by
    apply CrossSection.Center.fixed hs.connected g
    intro t
    obtain ⟨u,hu⟩ := hh t
    rw [←hu,←map_mul,←map_mul]
    exact congrArg π.point (commute_range U hy (hU ⟨u,rfl⟩)).eq
  obtain ⟨t,he⟩ := hw
  obtain ⟨v,hv⟩ := hh t
  have hk : y * (T.τ v)⁻¹ ∈ C := MonoidHom.mem_ker.mpr
    (by rw [map_mul,map_inv,hv,he,mul_inv_cancel])
  have e : (y * (T.τ v)⁻¹)^Nat.card C = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_,hk⟩ : C)))
  rw [(commute_range U hy (hU ⟨v,rfl⟩)).inv_right.mul_pow,inv_pow,mul_inv_eq_one] at e
  rw [e]
  exact T.τ.range.pow_mem ⟨v,rfl⟩ _

variable [Algebra.FiniteType K B]

/-- A section over one maximal torus suffices to trivialize the isogeny. -/
theorem split_test (hs : SmoothConnected G) (rad : Radical p G)
    (hy : SmoothConnected Y) (hπ : CentralIsogeny π) {T : G.Torus r}
    (ht : T.Maximal) (s : Y.SplitMap r) (he : ∀ t, π.point (s.hom K t) = T.τ t) :
    ∃ e : Y.Isomorphism G, e.hom = π := by
  let := hs.domain p
  obtain ⟨up,dn,hup,hdn,hud⟩ := ManuscriptOpposition.opposite_pair T
    (ManuscriptOpposition.criteria hs rad T ht)
  let D : G.Flag := ⟨r,T,ht,up,dn,hup,hdn,hud⟩
  have hD := CrossSection.self p hs D
  obtain ⟨d⟩ := ManuscriptBound.data_exists p hs D hD
  have g := ManuscriptBound.geometry p hs d hD
  have hi := torus_lift_closed s he
  have hm : hi.torus.Maximal := maximal_section p hs g hπ hi.torus he
  have hr : (Hom.id Y).pull.range = π.pull.range := by
    refine le_antisymm ?_ (fun a _ => ⟨a,rfl⟩)
    intro a _
    apply (hπ.rightInvariants_eq a).mpr
    intro S _ _ y z hz
    have hw := centralizer hy (radical_up rad hπ) hm (x := z)
      (fun _ => (Subgroup.mem_center_iff.mp (hπ.central S z hz) _).symm)
    rw [hi.recover] at hw
    obtain ⟨t,rfl⟩ := hw
    rw [torus_lift_eval s he] at hz
    have he' : t = 1 := T.splitMap_closed.1 S (hz.trans (map_one _).symm)
    rw [he',map_one,mul_one]
  exact tower_iso (Hom.id Y) π (fun _ _ h => h) hπ.pull_injective hr

theorem simply (hs : SmoothConnected G) (rad : Radical p G) (g : Geometry d)
    (hp : _root_.commutator (G.Point K) = ⊤) (hy : SmoothConnected Y) (hπ : CentralIsogeny π)
    (T : Y.Torus (size d)) (ht : ∀ t, π.point (T.τ t) = scTorusMap d K (tupleMap d K t)) :
    SimplyConnected Y := by
  let := hs.domain p
  obtain ⟨P⟩ := g.pins
  have hY := perfect_up p hp hy hπ
  intro U _ _ _ W σ red hσ
  have hw : SmoothConnected W := ⟨red.smooth,red.connected⟩
  let := hw.domain p
  have hcomp := composite W.separating_of_reduced (perfect_up p hY hw hσ) hπ hσ
  obtain ⟨s,h⟩ := SpringerOddConverse.lift P hcomp
  apply split_test hy (radical_up rad hπ) hw hσ (maximal p hs g hp hπ T ht) s
  apply ground_torus_rigid hπ (σ.point.comp (s.hom K)) T.τ
  intro t
  exact (h K t).trans (ht t).symm

omit [Algebra.FiniteType K B] in
theorem exists_cover (ho : p ≠ 2) (hs : SmoothConnected G) (rad : Radical p G)
    (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom G), SchemeCover π ∧ Radical p Y ∧
        _root_.commutator (Y.Point K) = ⊤ ∧ ∃ (V : Y.Flag) (d : V.Data), CorootBasis d := by
  let := SpringerLegacyRadical.two_nonzero (K := K) ho
  obtain ⟨F,d,g⟩ := ManuscriptOpposition.geometry hs rad
  obtain ⟨B,_,_,_,Y,π,hy,hπ,T,hT⟩ := based_isogeny p hs g hp
  have hsy := simply hs rad g hp hy hπ T (by rw [←T.splitMap_ground];exact hT K)
  have hr := radical_up rad hπ
  have hpy := perfect_up p hp hy hπ
  obtain ⟨V,v,_⟩ := ManuscriptOpposition.geometry hy hr
  exact ⟨B,inferInstance,inferInstance,inferInstance,Y,π,
    ⟨SpringerLegacyRadical.reductive ho hy,hπ,hsy⟩,hr,hpy,V,v,
    (SpringerLegacyRadical.comparison ho hy hr hpy v).mpr hsy⟩

#print axioms composite
#print axioms split_test
#print axioms simply
#print axioms exists_cover

end SpringerGeometricConstruction
