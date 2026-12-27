import CharTwo.CoverRank
import CharTwo.VertexHaarReverse
import CharTwo.CoverStabilizer

/-!
# Tangents on the reduced orbit cover

For any orbit row, an ordinary derivation of the source ring becomes a tangent at
the identity coset after taking square roots on the covering orbit. The orbit map
onto that cover has full rank, so this tangent lifts to the Lie algebra, even if
the orbit map onto the original cone is inseparable.
-/

namespace PhaseTwo.Rigid

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {n : ℕ}

/-- The square root of orbit evaluation as a semilinear map on the original ring. -/
def root (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (f : C →ₐ[K] X.firstInvariants) (s : G.Smooth) : C →+* A :=
  (X.orbitRoot y f s).toRingHom.comp (Untwist.of K C).toRingHom

variable {X : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] X.firstInvariants} (s : G.Smooth)

theorem root_sq (x : C) :
    (root X y f s x)^2 = X.pullOrbit y f x :=
  X.orbitRoot_sq y f s (Untwist.of K C x)

theorem root_injective (h : X.OrbitRow y f F n) :
    Function.Injective (root X y f s) :=
  (X.orbitRoot_injective y f s h.algebra_embedding).comp (Untwist.of K C).injective

theorem root_all (h : X.OrbitRow y f F n) (a : A)
    (ha : a ∈ G.rightInvariants (X.stabilizer y)) :
    ∃ x : C, root X y f s x = a := by
  rw [← h.bounds.root_range s] at ha
  obtain ⟨x,hx⟩ := ha
  exact ⟨Untwist.val x,hx⟩

include s in
/-- Tangent pullback on the cover is onto every derivation at the chosen coset. -/
theorem tangent_lift [Algebra.FiniteType K B] [IsDomain A] (h : X.OrbitRow y f F n)
    (d : X.reducedRight y →ₗ[K] K) (hd : Stabilizer.Tangent (X.coverPoint y) d) :
    ∃ v : G.lie, ∀ a : X.reducedRight y, v.val.lin a.val = d a := by
  let := h.right_finiteType s
  let Z := X.coverAction y s
  let z := X.coverPoint y
  obtain ⟨t,u,ht,hu⟩ := tangent_coordinates_of_dense (X.cover_dense y s)
    h.right_dimension (h.cover_rank s)
  obtain ⟨v,hv⟩ := hu (fun i => d (u i))
  have eq : Z.orbitDifferential z v - d = 0 := by
    apply ht K
    · intro a b
      simp only [LinearMap.sub_apply, orbitDifferential_mul, hd a b, smul_eq_mul, mul_sub, z]
      abel
    · intro i
      exact sub_eq_zero.mpr (hv i)
  refine ⟨v, fun a => ?_⟩
  have hh := LinearMap.congr_fun (sub_eq_zero.mp eq) a
  dsimp only [Z,z] at hh
  rw [orbitDifferential_inverse, X.cover_orbit y s, Cartier.tangent_inv] at hh
  exact hh

/-- A linear derivation remains linear after untwisting the scalar action. -/
def untwistEnd (D : C →ₗ[K] C) : Untwist K C →ₗ[K] Untwist K C where
  toFun x := Untwist.of K C (D (Untwist.val x))
  map_add' x y := congrArg (Untwist.of K C) (map_add D (Untwist.val x) (Untwist.val y))
  map_smul' c x := by
    rw [Untwist.val_smul, map_smul, RingHom.id_apply, Untwist.smul_of]

theorem derivation_lift [Algebra.FiniteType K B] [IsDomain A] (h : X.OrbitRow y f F n)
    (D : C →ₗ[K] C) (hD : ∀ x y, D (x*y) = D x * y + x * D y) :
    ∃ v : G.lie, ∀ x : C, v.val.lin (root X y f s x) = G.ε (root X y f s (D x)) := by
  let e := h.squareRoot s
  let z := X.coverPoint y
  let d := z.toLinearMap.comp (e.toLinearMap.comp ((untwistEnd D).comp e.symm.toLinearMap))
  have hh : Stabilizer.Tangent z d := by
    intro a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    have hm : untwistEnd D (a * b) =
        untwistEnd D a * b + a * untwistEnd D b :=
      congrArg (Untwist.of K C) (hD (Untwist.val a) (Untwist.val b))
    simp only [d, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      map_mul, AlgEquiv.symm_apply_apply, hm, map_add, smul_eq_mul]
    ac_rfl
  obtain ⟨v,hv⟩ := tangent_lift s h d hh
  refine ⟨v, fun x => ?_⟩
  have he := hv (e (Untwist.of K C x))
  simp only [d, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_apply_apply] at he
  exact he

end
end PhaseTwo.Rigid

