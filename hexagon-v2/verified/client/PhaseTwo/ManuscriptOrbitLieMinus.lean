import PhaseTwo.ManuscriptOrbitLieCorrTorus

/-!
# The Lie algebra of the central translating subgroup

The additive equations, in the ambient Lie algebra, agree exactly with
membership of the associated dual-number point in C ∩ (1 − w)T.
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

def minus (π : Y.Hom G) (F : Y.Flag) (w : F.P ≃ₗ[ℤ] F.P) : Submodule K Y.lie where
  carrier := {v | π.tangent v = 0 ∧ v ∈ subgroupLie F.T.τ.range ∧
    ∀ a, w a = a → F.T.dChar a v = 0}
  zero_mem' := ⟨map_zero _,Submodule.zero_mem _,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro v v' ⟨hv,ht,hw⟩ ⟨hv',ht',hw'⟩
    exact ⟨by rw [map_add,hv,hv',add_zero],Submodule.add_mem _ ht ht',
      fun a ha => by rw [map_add,hw a ha,hw' a ha,add_zero]⟩
  smul_mem' := by
    rintro c v ⟨hv,ht,hw⟩
    exact ⟨by rw [map_smul,hv,smul_zero],Submodule.smul_mem _ _ ht,
      fun a ha => by rw [map_smul,hw a ha,smul_zero]⟩

theorem minus_kernel : minus π F w ≤ π.tangent.ker := fun _ hv => hv.1

variable [IsAlgClosed K]

theorem character_value (T : Y.Torus r) (a : Lattice r) (t : Fin r → Rˣ) :
    (T.splitMap.hom R t).eval (T.charLift a) = ↑(ringCharacter a t) := by
  have h : T.splitMap.pull (T.charLift a) = AddMonoidAlgebra.single a 1 := by
    apply SplitMap.laurent_ext
    intro u
    rw [← T.splitMap.hom_eval,T.splitMap_ground,T.charLift_eval,SplitMap.eval_single,one_smul]
    rfl
  rw [T.splitMap.hom_eval,h,SplitMap.eval_single,one_smul]
  rfl

theorem character_step {t : Fin r → (Trunc K 2)ˣ} (ht : T.splitMap.hom _ t = step v)
    (a : Lattice r) :
    T.dChar a v = 0 ↔ ringCharacter a t = 1 := by
  have he := Translation.step_zero (v := v) (T.charLift a - 1) (by
    rw [map_sub,map_one,Point.one_eval,Algebra.algebraMap_self_apply,T.charLift_origin,sub_self])
  rw [map_sub,((AffineGroup.mem_lie _).mp v.property).one,sub_zero,map_sub,map_one,
    ← ht,character_value,sub_eq_zero] at he
  exact he.trans ⟨fun h => Units.ext h,fun h => by rw [h,Units.val_one]⟩

theorem step_minus :
    v ∈ minus π F w ↔ step v ∈ Translation.minus π F w (Trunc K 2) := by
  have hk : π.tangent v = 0 ↔ π.point (step v) = 1 := by
    rw [← (step_injective (G := G)).eq_iff]
    exact by rw [step,step,dual_zero,dual_map]
  have ht : v ∈ subgroupLie F.T.τ.range ↔ step v ∈ (F.T.splitMap.hom (Trunc K 2)).range := by
    rw [← tangent_closed,Translation.step_subgroup,F.T.splitMap_range]
    rfl
  rw [Translation.minus_iff,← hk]
  constructor
  · rintro ⟨hv,hu,he⟩
    obtain ⟨t,h⟩ := ht.mp hu
    exact ⟨hv,t,fun a ha => (character_step h a).mp
      (he a ((mem_fixedLattice _ _).mp ha)),h⟩
  rintro ⟨hv,t,hc,h⟩
  exact ⟨hv,ht.mpr ⟨t,h⟩,fun a ha => (character_step h a).mpr
    (hc a ((mem_fixedLattice _ _).mpr ha))⟩

theorem minus_tangent (h : ∀ (R : Type) [CommRing R] [Algebra K R],
    U.points R = Translation.minus π F w R) : minus π F w = tangent U := by
  ext v
  rw [step_minus,Translation.step_subgroup,h]

end PhaseTwo.ManuscriptOrbit.LieTranslation
