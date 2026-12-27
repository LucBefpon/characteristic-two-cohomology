import PhaseTwo.RepIntermediate
import PhaseTwo.RepAxisTangent

/-!
# The first untwist at an open orbit point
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
open CharTwo.Vertex CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open scoped Classical

variable {J : Finset F.P} {w : F.P ≃ₗ[ℤ] F.P}

def rootPull (X : G.AlgebraAction B) (x : B →ₐ[K] K) (s : G.Smooth) :=
  X.orbitRoot x (AlgHom.id K X.firstInvariants) s

def rootPoint (X : G.AlgebraAction B) (x : B →ₐ[K] K) (s : G.Smooth) :=
  G.ε.comp (rootPull X x s)

theorem rootPull_sq (s : G.Smooth) (b : Untwist K X.firstInvariants) :
    rootPull X x s b ^ 2 = X.orbitAt x b.val.val :=
  X.orbitRoot_sq x (AlgHom.id K X.firstInvariants) s b

theorem rootPull_act (s : G.Smooth) (g : G.Point K) (b : Untwist K X.firstInvariants) :
    rootPull X x s ((firstUntwist X s).act g b) = G.regularL g (rootPull X x s b) :=
  X.orbitRoot_act x (AlgHom.id K X.firstInvariants) s (firstAction X s)
    (first_factors X s) (first_equivariant X s) g b

theorem rootPoint_orbit (X : G.AlgebraAction B) (x : B →ₐ[K] K) (s : G.Smooth) :
    (firstUntwist X s).orbitAt (rootPoint X x s) = rootPull X x s := by
  apply AlgHom.ext
  intro b
  apply G.separating_of_smooth s
  intro g
  rw [orbitAt_eval]
  change G.ε (rootPull X x s ((firstUntwist X s).act g⁻¹ b)) = _
  rw [rootPull_act,← G.regular_one,regular_left,
    inv_inv,mul_one,regular_apply]

theorem rootPoint_detects (s : G.Smooth) (h : X.BorelDetects x F) :
    (firstUntwist X s).BorelDetects (rootPoint X x s) F := by
  intro b hb
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change b.val.val = 0
  apply h
  intro g hg
  rw [← rootPull_sq (x := x) s b,map_pow,← rootPoint_orbit,hb g hg,zero_pow (by decide : 2 ≠ 0)]

theorem high_eval (red : G.Reductive) (h : X.BorelDetects x F)
    {a : F.P} {b : B} (hb : d.weights.Highest X.rep.onPoints a b) (hn : b ≠ 0) :
    x b ≠ 0 := by
  intro he
  apply hn
  apply h
  intro g hg
  have hi := F.plus.inv_mem hg
  rw [(d.halves red).1] at hi
  obtain ⟨t,ht,v,hv,hm⟩ := F.T.half_mem.mp hi
  have hv' : v ∈ F.U := by rw [(d.radicals red).1]; exact hv
  rw [orbitAt_eval,← X.act_rep,← hm,map_mul,mul_apply_eq_comp,hb.2 v hv',
    (d.weights.mem_eig _).mp hb.1 t ht,map_smul,he,smul_zero]


end PhaseTwo.Rep
