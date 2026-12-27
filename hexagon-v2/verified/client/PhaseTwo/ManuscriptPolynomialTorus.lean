import PhaseTwo.ManuscriptPolynomialLattice
import PhaseTwo.UpperFieldParam
import PhaseTwo.ResidualCocharPosition
import PhaseTwo.DerivedMinor

/-!
# The central subtorus complementary to the commutator group
-/
namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi CharTwo.Extension.FaceData
open PhaseTwo.ManuscriptOrbit.Smooth PhaseTwo.ManuscriptLate.Blocks
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {d : F.Data} {r n : ℕ}

open PhaseTwo.Residual PhaseTwo.UpperField
open CharTwo.ExtensionA204.IntegrationDischarge

namespace Complement
variable [Infinite K]

def torus (c : Complement d r) : (splitTorus K r).Hom G :=
  ofSplit (cochart F.T (torusDual c.p))

theorem torus_point (c : Complement d r) (t : TorusPoints K r) :
    c.torus.point ((splitTorus_chart K r).τ t) = F.T.τ (pullPoints K c.p t) := by
  change (ofSplit (cochart F.T (torusDual c.p))).point ⟨SplitMap.eval K t⟩ = _
  rw [ofSplit_point]
  change F.T.splitMap.hom K (pushUnits K (torusDual c.p) t) = _
  rw [F.T.splitMap_ground,pushUnits_dual]

omit [Infinite K] in
theorem commute_u {a : F.P} (p : F.Parameter a) {t : TorusPoints K F.rank}
    (h : character a t = 1) (x : K) : Commute (F.T.τ t) (p.u x) := by
  have he := p.scales t x
  rw [h,Units.val_one,one_mul] at he
  exact mul_inv_eq_iff_eq_mul.mp he

end Complement

namespace Complement
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem central (c : Complement d r) (red : G.Reductive) (x : (splitTorus K r).Point K) :
    c.torus.point x ∈ Subgroup.center (G.Point K) := by
  obtain ⟨t,rfl⟩ := splitTorus_chart_surjective K r x
  rw [c.torus_point]
  let z := F.T.τ (pullPoints K c.p t)
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let := red.domain
  let p := rank.rootGroups hnd
  have he : Subgroup.centralizer ({z} : Set (G.Point K)) = ⊤ := by
    apply LeviCheck.Position.simple_generate red d p
    · rintro _ ⟨s,rfl⟩
      exact Subgroup.mem_centralizer_iff.mpr (by
        rintro _ rfl
        exact ((Commute.all _ s).map F.T.τ).eq)
    intro a ha hs y
    have h : character a (pullPoints K c.p t) = 1 := by
      rw [Lattice.character_pull,show c.p a = 0 from c.annul ⟨a,hs⟩,character_zero]
    have hn : character (-a) (pullPoints K c.p t) = 1 := by rw [character_neg,h,inv_one]
    exact ⟨Subgroup.mem_centralizer_iff.mpr (by
      rintro _ rfl
      exact (commute_u (p.root a ha).plus h y).eq),
      Subgroup.mem_centralizer_iff.mpr (by
        rintro _ rfl
        exact (commute_u (p.root a ha).minus hn y).eq)⟩
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  have hg : g ∈ Subgroup.centralizer ({z} : Set (G.Point K)) := by rw [he]; exact Subgroup.mem_top _
  exact (Subgroup.mem_centralizer_iff.mp hg z (Set.mem_singleton z)).symm

theorem generate (c : Complement d r) (red : G.Reductive) :
    _root_.commutator (G.Point K) ⊔ (c.torus.point (R := K)).range = ⊤ := by
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let := red.domain
  have he := torus_generate red (rank.rootGroups hnd)
  rw [simple_eq red] at he
  apply top_unique
  rw [← he]
  refine sup_le ?_ le_sup_left
  rintro _ ⟨t,rfl⟩
  let y := pullPoints K c.s t
  let z := pullPoints K c.p y
  obtain ⟨u,hu⟩ := solve_torus rank.support (t * z⁻¹) (by
    intro a ha
    rw [character_mul,character_inv,show z = _ from rfl,Lattice.character_pull,
      show y = _ from rfl,Lattice.character_pull,c.left a ha,mul_inv_cancel])
  have hm := sc_mem red d u
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,hu,map_mul,map_inv] at hm
  have hz : F.T.τ z ∈ (c.torus.point (R := K)).range :=
    ⟨(splitTorus_chart K r).τ y,c.torus_point y⟩
  simpa only [inv_mul_cancel_right] using
    (show F.T.τ t * (F.T.τ z)⁻¹ * F.T.τ z ∈
        _root_.commutator (G.Point K) ⊔ (c.torus.point (R := K)).range from
      Subgroup.mul_mem _ (Subgroup.mem_sup_left hm) (Subgroup.mem_sup_right hz))

end Complement

end
end PhaseTwo.ManuscriptPolynomial
