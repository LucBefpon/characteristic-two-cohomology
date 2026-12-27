import PhaseTwo.HeightKernelScalar
import PhaseTwo.HeightRational
import CharTwo.VertexUpperRadical

/-! # Descent of eigenspaces and invariants for affine group schemes -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}

theorem invariants_iff (v : H.Hom G) (X : G.AlgebraAction R) (x : R) :
    x ∈ v.invariants X ↔ (X.alongHom v).ρ x = x ⊗ₜ[K] 1 := by
  constructor
  · intro hx
    rw [← (X.alongHom v).point_universal,X.alongHom_point]
    exact hx _ _ _
  intro hx S _ _ p g
  rw [← X.alongHom_point,(X.alongHom v).point_def,hx,productMap_apply_tmul,map_one,mul_one]

theorem along_act (v : H.Hom G) (X : G.AlgebraAction R) (g : H.Point K) (x : R) :
    (X.alongHom v).act g x = X.act (v.point g) x := by
  rw [AlgebraAction.act,X.alongHom_point]
  rfl

theorem eigen_points (sep : H.separating) (v : H.Hom G) (X : G.AlgebraAction R)
    (x : R) (b : B) : (X.alongHom v).ρ x = x ⊗ₜ[K] b ↔
      ∀ g : H.Point K, X.act (v.point g) x = g.eval b • x := by
  constructor
  · intro hx g
    rw [← along_act]
    change specialize R g ((X.alongHom v).ρ x) = _
    rw [hx,specialize_simple]
  intro h
  apply sep.specialize_ext
  intro g
  rw [specialize_simple,← h]
  exact along_act _ _ _ _

theorem invariants_points (sep : H.separating) (v : H.Hom G) (X : G.AlgebraAction R)
    (x : R) : x ∈ v.invariants X ↔ ∀ g : H.Point K, X.act (v.point g) x = x := by
  rw [invariants_iff,eigen_points sep]
  simp only [map_one,one_smul]

open HeightField
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)
    {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

include he

theorem eigen_part {x : S} {a : A} (hx : Y.ρ x = x ⊗ₜ[L] ((1:L) ⊗ₜ[K] a))
    (b : L →ₗ[K] K) : X.ρ (h.part b x) = h.part b x ⊗ₜ[K] a := by
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  let v := Dual.ofLin G u
  rw [Bar.FiniteGroup.slice_simple]
  change X.rep.action v (h.part b x) = v.lin a • h.part b x
  rw [HeightGraded.part_linear h h _ _ (upper_action h he v) b x]
  change h.part b (Bar.FiniteGroup.slice (upperDual L v).lin (Y.ρ x)) = _
  rw [hx,Bar.FiniteGroup.slice_simple,upperDual_apply]
  exact (HeightGraded.part_linear h h (v.lin a • LinearMap.id)
    (algebraMap K L (v.lin a) • LinearMap.id)
    (fun r => (ground_scale h (v.lin a) r).symm) b x).symm

theorem invariant_spaces (v : H.Hom G) :
    extendSpace h (v.invariants X).toSubmodule =
      ((v.scalarExtension L).invariants Y).toSubmodule := by
  have hv := HeightKernel.along_scalar h he v
  refine le_antisymm ((extend_le h _ _).mpr ?_) ?_
  · intro x hx
    have hm := (invariants_iff v X x).mp hx
    apply (invariants_iff _ _ _).mpr
    rw [hv,hm,h.coactionMap_tmul]
    rfl
  intro x hx
  have hm := (invariants_iff (v.scalarExtension L) Y x).mp hx
  rw [mem_extendSpace]
  intro b
  exact (invariants_iff v X _).mpr (eigen_part h hv (a := 1) hm b)

end PhaseTwo.UpperField
