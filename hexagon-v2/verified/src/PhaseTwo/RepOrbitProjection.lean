import PhaseTwo.RepProjection

/-!
# Equivariant retraction onto every normalized involution orbit closure
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood

theorem model_motion (red : G.Reductive) (x : Null G) (g : G.Point K) :
    _root_.PhaseTwo.DefectGood.Matches g
      ((groupAction red x).stabilizer (groupPoint red x))
      ((groupAction red x).orbitDifferential (groupPoint red x)).ker
      ((groupAction red (tr x g)).stabilizer (groupPoint red (tr x g)))
      ((groupAction red (tr x g)).orbitDifferential (groupPoint red (tr x g))).ker := by
  rw [(group_model red x).stabilizer,(group_model red (tr x g)).stabilizer,
    model_differential red.smooth (group_model red x),
    model_differential red.smooth (group_model red (tr x g)),atE,atE]
  have he : (expPoint red (tr x g)).val = g * (expPoint red x).val * g⁻¹ :=
    expPoint_equivariant red g x
  let n := (expPoint red x).val
  constructor
  · intro k
    rw [mem_involution_stabilizer_iff,mem_involution_stabilizer_iff,he]
    constructor
    · intro hk
      calc _ = g⁻¹ * (k * (g * n * g⁻¹) * k⁻¹) * g := by group; rfl
           _ = n := by rw [hk]; group; rfl
    · intro hk
      calc _ = g * ((g⁻¹ * k * g) * n * (g⁻¹ * k * g)⁻¹) * g⁻¹ := by group; rfl
           _ = _ := by rw [hk]
  intro v
  rw [involution_kernel,involution_kernel,he,localAd_mul,localAd_mul]
  exact ⟨fun h => (localAdEquiv g).injective (by
    change localAd g _ = localAd g (localAd g⁻¹ v)
    rw [h,← localAd_mul,mul_inv_cancel,localAd_one]),fun h => by
    rw [h,← localAd_mul,mul_inv_cancel,localAd_one]⟩

theorem orbit_projection (red : G.Reductive) (d : F.Data) (x : Null G) :
    Nonempty (FieldProjection ((groupAction red x).stabilizer (groupPoint red x))
      ((groupAction red x).orbitDifferential (groupPoint red x)).ker) := by
  obtain ⟨g,_,w,hn,_,ho,_⟩ := exists_unobstructed red d x
  exact ⟨transport_projection (model_motion red x g) (open_projection red d (tr x g) hn ho)⟩

theorem orbit_normal_split (red : G.Reductive) (x : Null G) :
    Nonempty (SplitAlgebra (firstUntwist (groupAction red x) red.smooth)
      (orbit_normal_action red x)) := by
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨q⟩ := orbit_projection red d x
  let Y := groupAction red x
  let y := groupPoint red x
  have h := (group_model red x).bounds red.smooth (group_full red x (cone_full red x))
  refine ⟨q.asSplit red.smooth (h.rootEquiv red.smooth) ?_⟩
  exact Y.orbitRoot_act y (AlgHom.id K Y.firstInvariants) red.smooth
    (firstAction Y red.smooth) (first_factors Y red.smooth) (first_equivariant Y red.smooth)


end PhaseTwo.Rep
