import PhaseTwo.ManuscriptPicardDiagonalMap

/-!
# Independent torus directions from the entire weight lattice

A linear relation at the identity propagates to every translate.
Taking weight components forces it to vanish on the lattice generators.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal

namespace Toral
variable [IsAlgClosed K] {f : R →ₐ[K] A} {i j : F.P} {a b : A}

abbrev axes (d : F.Data) (f : R →ₐ[K] A) := Fin (finrank ℤ (lattice d f))

abbrev coords (d : F.Data) (f : R →ₐ[K] A) : Module.Basis (axes d f) ℤ (lattice d f) :=
  Module.finBasis ℤ (lattice d f)

def radial (d : F.Data) (f : R →ₐ[K] A) (i : axes d f) : R →ₗ[K] A :=
  euler ((coords d f).coord i)

theorem radial_law (d : F.Data) (f : R →ₐ[K] A) (i : axes d f) :
    Operator Y f (radial d f i) := euler_law _

theorem propagate (sep : Y.separating) (hf : Stable Y f) {c : axes d f → K}
    (h : ∀ r : R, ∑ i, c i * Y.ε (radial d f i r) = 0) (r : R) :
    ∑ i, c i • radial d f i r = 0 := by
  apply sep
  intro g
  obtain ⟨t,ht⟩ := hf g⁻¹ r
  have he (i : axes d f) : g.eval (radial d f i r) = Y.ε (radial d f i t) := by
    rw [(radial_law d f i).equivariant g⁻¹ r t ht,Y.regularL_apply,left_counit]
  rw [map_sum,map_zero]
  simpa only [map_smul,he,smul_eq_mul] using h t

def covector (c : axes d f → K) : lattice d f →ₗ[ℤ] K where
  toFun x := ∑ i, c i * ((coords d f).coord i x : K)
  map_add' x y := by simp only [map_add,Int.cast_add,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,Int.cast_mul,zsmul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem on_weight (sep : Y.separating) (hf : Stable Y f) {c : axes d f → K}
    (h : ∀ r : R, ∑ i, c i * Y.ε (radial d f i r) = 0) {t : F.P}
    (ht : ∃ r : R, t ∈ rightSupport d (f r)) :
    covector c ⟨t,Submodule.subset_span ht⟩ = 0 := by
  obtain ⟨r,hr⟩ := ht
  have hm := included d f r hr
  have hp := congrArg (d.rightSplit.proj t) (propagate sep hf h r)
  change d.rightSplit.proj t (∑ i, c i • scale d (total ((coords d f).coord i)) (f r)) =
      d.rightSplit.proj t 0 at hp
  simp only [map_sum,map_smul,project_scale,total_apply _ t hm,smul_smul,← Finset.sum_smul,
    map_zero] at hp
  exact (smul_eq_zero.mp hp).resolve_right (rightSupport_iff.mp hr)

theorem radial_independent (sep : Y.separating) (d : F.Data) (hf : Stable Y f) :
    Independent Y (radial d f) := by
  intro c h i
  have hz (t : F.P) (ht : t ∈ lattice d f) : covector c ⟨t,ht⟩ = 0 := by
    induction ht using Submodule.span_induction with
    | mem t ht => exact on_weight sep hf h ht
    | zero => exact map_zero _
    | add a b ha hb ha' hb' =>
      change covector c (⟨a,ha⟩ + ⟨b,hb⟩) = 0
      rw [map_add,ha',hb',zero_add]
    | smul r x hx hx' =>
      change covector c (r • ⟨x,hx⟩) = 0
      rw [map_smul,hx',smul_zero]
  have he : covector c ((coords d f) i) = 0 := hz _ ((coords d f) i).property
  simpa [covector,Module.Basis.coord_apply,Finsupp.single_apply] using he

end Toral
end PhaseTwo.ManuscriptPicard
