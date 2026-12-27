import PhaseTwo.IntegrationCover

/-! # Every square on the parameter space comes from an infinitesimal invariant -/
namespace PhaseTwo.IntegrationCover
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
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)

theorem ray_fixed {a : G.Cone} (ha : a ∈ (G.coneAction red.smooth).firstInvariants)
    (n : ℕ) :
    (LineRing.ray (AlgHom.id K G.Cone) a).coeff n ∈ (G.coneAction red.smooth).firstInvariants := by
  rw [AlgebraAction.mem_first]
  intro R _ _ p g hg
  have h : G.InFirst (Point.extend (CAlgHom (R := K) (A := R)) g) := by
    intro b
    change (CAlgHom (R := K) (g.eval b))^2 = _
    rw [← _root_.map_pow,hg b,_root_.map_pow,AlgHom.commutes]
  have e : LineRing.ray ((G.coneAction red.smooth).point p g) a = LineRing.ray p a := by
    rw [LineRing.ray_act red]
    exact ha _ _ _ h
  have he (z : G.Cone →ₐ[K] R) :
      z ((LineRing.ray (AlgHom.id K G.Cone) a).coeff n) = (LineRing.ray z a).coeff n := by
    have hm := LineRing.ray_map (AlgHom.id K G.Cone) z
    rw [AlgHom.comp_id] at hm
    rw [← hm]
    exact (coeff_map z.toRingHom _).symm
  rw [he,he,e]

theorem scalar_fixed (a : G.Cone)
    (ha : a ∈ LineRing.scalars red (AlgHom.id K G.Cone)) :
    a ∈ (G.coneAction red.smooth).firstInvariants := by
  classical
  obtain ⟨b,_,ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp ha
  exact ray_fixed red (red.extEvaluation (fromGroup red b)).property _

theorem original_fixed (z : Coord red) :
    RootExtension.original K (LineRing.scalars red (AlgHom.id K G.Cone) : Set G.Cone) z ∈
      (G.coneAction red.smooth).firstInvariants := by
  let := (RootExtension.square K G.Cone).toAlgebra
  let s := (LineRing.scalars red (AlgHom.id K G.Cone) : Set G.Cone)
  let r := (G.coneAction red.smooth).firstInvariants
  have h (a : Untwist K G.Cone) (ha : a ∈ Algebra.adjoin G.Cone (Untwist.of K G.Cone '' s)) :
      (Untwist.of K G.Cone).symm a ∈ r := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b,hb,rfl⟩ := hx
      exact scalar_fixed red b hb
    | algebraMap b =>
      change b^2 ∈ r
      rw [← cone_lift red]
      exact (red.extEvaluation (fromCone red b)).property
    | add x y _ _ hx hy => rw [map_add]; exact r.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact r.mul_mem hx hy
  exact h z.val z.property

end
end PhaseTwo.IntegrationCover
