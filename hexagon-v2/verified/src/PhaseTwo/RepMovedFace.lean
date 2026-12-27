import PhaseTwo.RepGood
import PhaseTwo.RepMotion

/-!
# Every moving positive root is outside the face subsystem

The dominant character δ = 2ρ − w(2ρ) pairs strictly positively with all
moving positive roots. Its highest vector survives on the given orbit by
the normalizer coefficient test.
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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem highest_in_face (u : Upper d J X) {a : F.P} (v : X.upperFixed F)
    (hv : v.val ∈ d.weight X.rep a) (hn : v.val ≠ 0) : a ∈ CharTwo.Extension.FaceData.face d J := by
  by_contra ha
  apply hn
  have he : u.equiv v = 0 := by
    apply AddMonoidAlgebra.ext
    ext i
    exact (u.weight a v).mp hv i (fun h => ha (h ▸ i.property))
  exact congrArg Subtype.val (u.equiv.injective (he.trans (map_zero _).symm))

theorem reversed_in_face (red : G.Reductive) (x : Null G) (g : G.Point K)
    (u : Upper d J (firstUntwist (lieAct red x) red.smooth))
    (hn : F.Implements (expPoint red (tr x g)).val w.toLinearMap)
    {μ : F.P} (hμ : d.Dominant μ) (hw : w μ = -μ) : μ ∈ CharTwo.Extension.FaceData.face d J := by
  have hi : (expPoint red (tr x g)).val⁻¹ = (expPoint red (tr x g)).val :=
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (expPoint red (tr x g)).property)
  obtain ⟨v,hv,he⟩ := detected_line red (tr x g) hμ hn hi hw
  let m := moved_cone_model red x g
  let z : (firstUntwist (lieAct red x) red.smooth).upperFixed F :=
    ⟨lieU red x v.val,(lieU_equiv red x).map_upperFixed v.property⟩
  apply highest_in_face u z ((lieU_equiv red x).map_weight hv)
  intro hz
  have h0 : quotient x.property (G.evalH v.val.val) = 0 :=
    congrArg (fun a : Untwist K (lieRing red x) => a.val.val) hz
  apply he
  rw [← m.base,h0,map_zero]

theorem outside_of_moving (red : G.Reductive) (x : Null G) (g : G.Point K)
    (u : Upper d J (firstUntwist (lieAct red x) red.smooth)) (hj : OppositionStable d J)
    (hn : F.Implements (expPoint red (tr x g)).val w.toLinearMap)
    (hi : w.symm = w) (hp : ∀ b ∈ d.roots, w b = b ∨ -w b ∈ d.roots)
    {a : F.P} (ha : a ∈ d.roots) (hw : -w a ∈ d.roots) : a ∈ outRoots d J := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let δ := d.rootSum - w d.rootSum
  have hd : d.Dominant δ := by
    intro b hb
    rcases hp b hb with h|h
    · rw [show δ = _ from rfl,sub_pair,fixed_pair hn hb h,sub_self]
    exact (moved_pair rank.support hn hi hb h).le
  have he : w (w d.rootSum) = d.rootSum :=
    by
      conv_lhs => lhs; rw [← hi]
      exact w.symm_apply_apply _
  have hh : w δ = -δ := by rw [show δ = _ from rfl,map_sub,he,neg_sub]
  have hm := reversed_in_face red x g u hn hd hh
  have hJ : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  exact Finset.mem_sdiff.mpr ⟨ha,fun h => (moved_pair rank.support hn hi ha hw).ne'
    (pair_eq_zero_of_mem_subsystem hJ hm.2 h)⟩


end PhaseTwo.Rep
