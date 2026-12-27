import PhaseTwo.DerivedCoverSeparation

/-!
# The kernel is central on every test algebra
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X]
namespace Realization
variable (D : Realization G I X)

variable {R : Type} [CommRing R] [Algebra K R]

theorem commute_extend (z : D.group.Point R)
    (h : ∀ x : X, base R (D.point x) * z = z * base R (D.point x))
    (y : D.group.Point R) : y*z = z*y := by
  let l : R →ₐ[K] R ⊗[K] D.ring := includeLeft
  let u : D.group.Point (R ⊗[K] D.ring) := ⟨includeRight⟩
  let v := Point.extend l z
  let m (p : D.group.Point R) := productMap (AlgHom.id K R) p.eval
  have hl (p) : Point.extend (m p) v = z := by
    apply Point.ext
    apply AlgHom.ext
    intro s
    change m p (z.eval s ⊗ₜ[K] (1 : D.ring)) = z.eval s
    dsimp only [m]
    rw [productMap_apply_tmul,map_one,mul_one]
    rfl
  have hu (p) : Point.extend (m p) u = p := by
    apply Point.ext
    apply AlgHom.ext
    intro s
    change m p ((1 : R) ⊗ₜ[K] s) = p.eval s
    dsimp only [m]
    rw [productMap_apply_tmul,map_one,one_mul]
  have he : u*v = v*u := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply tensor_ext
    intro x
    rw [← show (D.point x).eval = eval D.ring x from rfl,← specialize_apply,← specialize_apply]
    let p := base R (D.point x)
    change (Point.extend (m p) (u*v)).eval a = (Point.extend (m p) (v*u)).eval a
    rw [map_mul,map_mul,hu,hl,h]
  have hh := congrArg (Point.extend (m y)) he
  rwa [map_mul,map_mul,hu,hl] at hh

variable [Finite I]

theorem central (hn : NoFiniteImage X) {z : D.group.Point R} (hz : D.morph.point z = 1) :
    z ∈ Subgroup.center (D.group.Point R) := by
  apply Subgroup.mem_center_iff.mpr
  apply D.commute_extend
  intro x
  rw [← mul_inv_eq_iff_eq_mul]
  apply D.kernel_ext hn _ hz
  · exact fun i => (D.characteristic i).fixed D.finite hn D.point x hz
  rw [map_mul,map_mul,map_inv,hz,mul_one,mul_inv_cancel]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem isogeny (red : G.Reductive) (hn : NoFiniteImage X) (hs : Function.Surjective D.π) :
    CentralIsogeny D.morph :=
  ⟨D.finite,D.faithful red hn hs,fun _ _ _ _ hz => D.central hn hz⟩

end Realization
end
end PhaseTwo.DerivedCover

