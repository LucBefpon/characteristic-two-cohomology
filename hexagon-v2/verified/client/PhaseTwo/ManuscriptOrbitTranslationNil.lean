import PhaseTwo.ManuscriptOrbitTranslationKernel
import PhaseTwo.ManuscriptOrbitFactor

/-!
# The group fiber over one is infinitesimal of height at most one

A kernel point whose square is one belongs to the maximal torus.
The deviations of its split coordinates from one generate a nilpotent
ideal in which every element has square zero.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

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


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem kernel_nil (redY : Y.Reductive) (F : Y.Flag) (hπ : CentralIsogeny π)
    {x : Y.Point R} (hk : π.point x = 1) (hs : x^2 = 1) :
    ∃ I : Ideal R, (∀ r ∈ I, r^2 = 0) ∧ (∃ m : ℕ, I^(2^m : ℕ) = ⊥) ∧ reduce I x = 1 := by
  have hc := hπ.central R _ hk
  obtain ⟨t,rfl⟩ := centralizer_torus redY F.maximal (x := x)
    (fun _ => (Subgroup.mem_center_iff.mp hc _).symm)
  have ht : t^2 = 1 := (F.T.splitMap_closed.1 R) (by rw [map_pow,hs,map_one])
  let a := fun i => (t i : R) - 1
  let I := Ideal.span (Set.range a)
  have h (r) (hr : r ∈ I) : r^2 = 0 := by
    change r ∈ Submodule.span R (Set.range a) at hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨i,rfl⟩ := hr
      change ((t i : R) - 1)^2 = _
      rw [AffineGroup.sub_sq K,one_pow,← Units.val_pow_eq_pow_val,
        show (t i)^2 = 1 from congrFun ht i,Units.val_one,sub_self]
    | zero => rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    | add r s _ _ hr hs => rw [AffineGroup.add_sq K,hr,hs,add_zero]
    | smul r s _ hs => rw [smul_eq_mul,mul_pow,hs,mul_zero]
  have hf : I.FG := Submodule.fg_span (Set.finite_range _)
  have hr : I ≤ (⊥ : Ideal R).radical := fun r hr => ⟨2,Ideal.mem_bot.mpr (h r hr)⟩
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr hf
  refine ⟨I,h,⟨m,bot_unique ((Ideal.pow_le_pow_right
    (Nat.lt_two_pow_self (n := m)).le).trans hm)⟩,?_⟩
  rw [reduce,F.T.splitMap.natural,← map_one (F.T.splitMap.hom (R ⧸ I))]
  apply congrArg (F.T.splitMap.hom (R ⧸ I))
  funext i
  apply Units.ext
  change Ideal.Quotient.mk I (t i : R) = 1
  rw [← map_one (Ideal.Quotient.mk I)]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))

end PhaseTwo.ManuscriptOrbit.Translation
