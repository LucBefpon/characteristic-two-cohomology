import PhaseTwo.LineRingGeometric

/-! # Conjugating a polynomial integration, with parameters in an algebra -/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] polynomial_reduced
variable (red : G.Reductive) (p : G.Cone →ₐ[K] R)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem adj_scale (g : G.Point R) (t : R) (u : A →ₗ[K] R) :
    G.adj g (t • u) = t • G.adj g u := by
  have hr (f v : A →ₗ[K] R) : G.conv f (t • v) = t • G.conv f v := by
    apply LinearMap.ext
    intro a
    rw [G.conv_apply,LinearMap.smul_apply,G.conv_apply,smul_eq_mul]
    generalize G.Δ a = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,mul_add]
    | tmul x y => rw [pair_tmul,pair_tmul,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]
  rw [AffineGroup.adj,AffineGroup.adj,hr]
  apply LinearMap.ext
  intro a
  rw [G.conv_apply,LinearMap.smul_apply,G.conv_apply,smul_eq_mul]
  generalize G.Δ a = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,mul_add]
  | tmul x y => rw [pair_tmul,pair_tmul,LinearMap.smul_apply,smul_eq_mul,mul_assoc]

theorem linear :
    G.vector ((ray p).comp G.polyD.restrict) =
      (X : R[X]) • ((CAlgHom (R := K) (A := R)).toLinearMap.comp (G.vector (p.comp G.polyD.restrict))) :=
  LinearMap.ext (ray_vector p)

theorem ray_act (g : G.Point R) :
    ray ((G.coneAction red.smooth).point p g) =
      (G.coneAction red.smooth).point (ray p) (Point.extend CAlgHom g) := by
  suffices he : (ray ((G.coneAction red.smooth).point p g)).comp G.polyD.restrict =
      ((G.coneAction red.smooth).point (ray p) (Point.extend CAlgHom g)).comp G.polyD.restrict by
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := G.polyD.restrict_surjective a
    exact DFunLike.congr_fun he b
  apply G.vector_injective
  rw [linear,G.cone_point,G.cone_point,linear,G.adj_extend,adj_scale]

theorem act (g : G.Point R) {q : G.Involutions →ₐ[K] R[X]} (h : Paired red (ray p) q) :
    Paired red (ray ((G.coneAction red.smooth).point p g))
      ((G.involutionAction red.smooth).point q (Point.extend CAlgHom g)) := by
  rw [ray_act red]
  exact h.act _

theorem mapped {q : G.Involutions →ₐ[K] R[X]} (h : Paired red (ray p) q)
    (v : R →ₐ[K] S) : Paired red (ray (v.comp p)) ((mapAlgHom v).comp q) := by
  rw [← ray_map]
  exact h.map _

theorem paired_orbit (x : Null G) {φ : (additiveLine K).Hom G}
    (hφ : LineField.Canonical red x φ) :
    ∃ q, Paired red (ray ((G.coneAction red.smooth).orbitAt (LineField.atNull x))) q := by
  have h : Paired red (ray (LineField.atNull x)) (LineField.pathPoint φ) := by
    rw [ray_reduced]
    exact hφ
  exact ⟨_,act red _ G.generic⁻¹ (mapped red _ h (Algebra.ofId K A))⟩

end
end PhaseTwo.LineRing
