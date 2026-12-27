import SpringerCorollary
import CharTwo.TowerGroup

/-!
# Ascent of the geometric simple-connectivity test

Carry the split torus over the first algebraic closure to a larger
algebraically closed field. Maximality follows by applying the first
field's scheme centralizer to a point over the larger field. The
signed commutator identities specialize to arbitrary coefficient rings.
-/
noncomputable section
namespace SpringerAscent
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.ManuscriptDetect
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Rep _root_.PhaseTwo.CoverAscent
open SpringerCoverComparison SpringerGroundComparison
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {π : G.Hom H}
    {F : G.Flag} {d : F.Data} {p r : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra.FiniteType K A]

omit [Fact p.Prime] [CharP K p] in
theorem extend (h : ConnectedReductive p G) (L : Type) [Field L] [Algebra K L] :
    ConnectedReductive p (G.extendField L) := by
  refine ⟨h.group.extend L,?_⟩
  intro M _ _ _
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  exact radical_up (h.radical M) (isogeny_of_iso (reverse (G.towerIso L M)))

section Closed
variable [IsAlgClosed K] (L : Type) [Field L] [Algebra K L]

theorem maximal (hs : SmoothConnected G) (rad : Radical p G)
    {T : G.Torus r} (hT : T.Maximal) : (scalar_torus L T).Maximal := by
  intro n U hU
  refine le_antisymm ?_ hU
  intro x hx
  have hc : G.restrictPoint L L x ∈ (T.splitMap.hom L).range := by
    apply SpringerCoverComparison.centralizer hs rad hT
    intro t
    rw [scalar_base,← map_mul,← map_mul]
    exact congrArg (G.restrictPoint L L) (Rep.commute_range U hx (hU ⟨_,rfl⟩)).eq
  obtain ⟨t,ht⟩ := hc
  exact ⟨t,(G.restrictPoint L L).injective ((scalar_ground L T t).trans ht)⟩

theorem closed [IsAlgClosed L] (hs : SmoothConnected G) (rad : Radical p G)
    (rl : Radical p (G.extendField L)) (hb : CorootBasis d) :
    SimplyConnected (G.extendField L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := hs.domain p
  have g := ManuscriptBound.geometry p hs d (CrossSection.self p hs F)
  obtain ⟨q⟩ := g.pins
  have hw : ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
      F.T.splitMap.hom S t ∈ _root_.commutator (G.Point S) :=
    fun _ _ _ => specialize_word _ (torus_generic q hb)
  intro U _ _ _ Z f hz hf
  obtain ⟨s,he⟩ := lift_torus hf (scalar L F.T.splitMap) (scalar_word L hw _ _)
  exact SpringerGeometricConstruction.split_test (hs.extend L) rl ⟨hz.smooth,hz.connected⟩
    hf (maximal L hs rad F.maximal) s (he L)

end Closed

theorem geometric (h : DerivedIsogeny p π) (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    SimplyConnected (G.extendField L) := by
  let E := AlgebraicClosure K
  let i : E →ₐ[K] L := IsAlgClosed.lift
  let : Algebra E L := i.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let := charP_of_injective_algebraMap (algebraMap K E).injective p
  obtain ⟨_,_,hb⟩ := h.simply
  have hs := closed L (h.source.group.extend E) (h.source.radical E)
    ((extend h.source E).radical L) hb
  exact (along (reverse (G.towerIso E L))).simply hs

theorem ascend (h : DerivedIsogeny p π) (L : Type) [Field L] [Algebra K L] :
    SimplyConnected (G.extendField L) := by
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  exact ((along (G.towerIso L M)).simply (geometric h M)).descend

#print axioms extend
#print axioms maximal
#print axioms closed
#print axioms geometric
#print axioms ascend
end SpringerAscent
