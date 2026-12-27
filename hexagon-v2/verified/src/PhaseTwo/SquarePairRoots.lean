import PhaseTwo.SquarePairTest

/-! # Existence and uniqueness of a partner over a reduced test algebra -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {B R : Type} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [IsReduced R]

theorem root_hom (f : B →+* R)
    (hc : ∀ c : K, f (algebraMap K B c) = algebraMap K R c ^ 2)
    (h : ∀ b, ∃ x, x^2 = f b) :
    ∃! g : B →ₐ[K] R, ∀ b, f b = g b ^ 2 := by
  choose g hg using h
  have one : g 1 = 1 := sq_injective K (by rw [hg,map_one,one_pow])
  have zero : g 0 = 0 := sq_injective K (by rw [hg,map_zero,zero_pow (by decide : 2 ≠ 0)])
  have mul (a b : B) : g (a*b) = g a * g b :=
    sq_injective K (by rw [mul_pow,hg,hg,hg,map_mul])
  have add (a b : B) : g (a+b) = g a + g b := by
    apply sq_injective K
    rw [AffineGroup.add_sq K,hg,hg,hg,map_add]
  have com (a : K) : g (algebraMap K B a) = algebraMap K R a :=
    sq_injective K ((hg _).trans (hc a))
  let u : B →ₐ[K] R :=
    { toFun := g, map_one' := one, map_mul' := mul, map_zero' := zero, map_add' := add,
      commutes' := com }
  exact ⟨u,fun b => (hg b).symm,fun v hv =>
    AlgHom.ext fun b => sq_injective K ((hv b).symm.trans (hg b).symm)⟩

theorem group_exists (x : G.Cone →ₐ[K] R) :
    (∃! y, Paired red x y) ↔ ∀ b, ∃ c : R, c^2 = x (forward red b) := by
  refine ⟨fun ⟨y,hy,_⟩ b => ⟨_,(hy.forward_eq b).symm⟩,fun h => ?_⟩
  obtain ⟨y,hy,_⟩ := root_hom (K := K) (x.toRingHom.comp (forward red))
    (fun c => by
      change x (forward red _) = _
      rw [forward_scalar,map_pow,AlgHom.commutes]) h
  have hp : Paired red x y := paired_iff_forward.mpr hy
  exact ⟨y,hp,fun _ hz => hz.right hp⟩

theorem cone_exists (y : G.Involutions →ₐ[K] R) :
    (∃! x, Paired red x y) ↔ ∀ a, ∃ c : R, c^2 = y (backward red a) := by
  refine ⟨fun ⟨x,hx,_⟩ a => ⟨_,(hx.backward_eq a).symm⟩,fun h => ?_⟩
  obtain ⟨x,hx,_⟩ := root_hom (K := K) (y.toRingHom.comp (backward red))
    (fun c => by
      change y (backward red _) = _
      rw [backward_scalar,map_pow,AlgHom.commutes]) h
  have hp : Paired red x y := paired_iff_backward.mpr hx
  exact ⟨x,hp,fun _ hz => hz.left hp⟩

end
end PhaseTwo.SquarePair
