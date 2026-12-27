import CharTwo.OrbitPullback

/-! # The orbit map after untwisting -/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

namespace Untwist

def extend (f : B →ₐ[K] C) : Untwist K B →ₐ[K] Untwist K C where
  __ := (of K C).toRingHom.comp (f.toRingHom.comp (of K B).symm.toRingHom)
  commutes' c := congrArg (of K C) (f.commutes (c^2))

theorem extend_apply (f : B →ₐ[K] C) (x : Untwist K B) :
    extend f x = of K C (f (val x)) := rfl

/-- Squaring is linear with values in the inverse scalar twist. -/
def squash (K A : Type) [Field K] [CharP K 2] [CommRing A] [Algebra K A] :
    A →ₐ[K] Untwist K A where
  toFun a := of K A (a^2)
  map_zero' := by rw [zero_pow (by decide : 2 ≠ 0), map_zero]
  map_one' := by rw [one_pow, map_one]
  map_add' x y := by rw [AffineGroup.add_sq K, map_add]
  map_mul' x y := by rw [mul_pow, map_mul]
  commutes' k := by rw [algebraMap_eq, map_pow (algebraMap K A)]

theorem squash_injective [CharP A 2] [IsReduced A] :
    Function.Injective (squash K A) := by
  intro x y h
  exact frobenius_inj A 2 ((of K A).injective h)

end Untwist

namespace AffineGroup.AlgebraAction
variable [Algebra.FiniteType K A] [IsAlgClosed K] {G : AffineGroup K A}
  (X : G.AlgebraAction B) (y : B →ₐ[K] K) (f : C →ₐ[K] X.firstInvariants) (s : G.Smooth)

/-- Restriction to the orbit before extracting roots. -/
def pullOrbit : C →ₐ[K] A := (X.orbitAt y).comp (X.firstInvariants.val.comp f)

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem pullOrbit_apply (x : C) : X.pullOrbit y f x = X.orbitAt y (f x).val := rfl

theorem root_exists (s : G.Smooth) (x : C) :
    ∃ a ∈ G.rightInvariants (X.stabilizer y), a^2 = X.pullOrbit y f x :=
  X.orbitAt_root y s (f x).property

/-- The square-root embedding of the untwisted source, before density
or fullness of either evaluation map has been established. -/
def orbitRoot (s : G.Smooth) : Untwist K C →ₐ[K] A :=
  let := s.reduced
  let := G.coordinate_char
  let e := AlgEquiv.ofInjective (Untwist.squash K A) Untwist.squash_injective
  e.symm.toAlgHom.comp ((Untwist.extend (X.pullOrbit y f)).codRestrict _ (fun x => by
    obtain ⟨a, _, ha⟩ := X.root_exists y f s (Untwist.val x)
    exact ⟨a, congrArg (Untwist.of K A) ha⟩))

theorem orbitRoot_sq (x : Untwist K C) :
    X.orbitRoot y f s x ^ 2 = X.pullOrbit y f (Untwist.val x) := by
  let := s.reduced
  let := G.coordinate_char
  let e := AlgEquiv.ofInjective (Untwist.squash K A) Untwist.squash_injective
  have hm : Untwist.extend (X.pullOrbit y f) x ∈ (Untwist.squash K A).range := by
    obtain ⟨a, _, ha⟩ := X.root_exists y f s (Untwist.val x)
    exact ⟨a, congrArg (Untwist.of K A) ha⟩
  exact (Untwist.of K A).injective (congrArg Subtype.val (e.apply_symm_apply ⟨_, hm⟩))

theorem orbitRoot_invariant (x : Untwist K C) :
    X.orbitRoot y f s x ∈ G.rightInvariants (X.stabilizer y) := by
  let := s.reduced
  let := G.coordinate_char
  obtain ⟨a, ha, he⟩ := X.root_exists y f s (Untwist.val x)
  have eq : X.orbitRoot y f s x = a := frobenius_inj A 2 ((X.orbitRoot_sq y f s x).trans he.symm)
  rwa [eq]

theorem orbitRoot_injective (h : Function.Injective (X.pullOrbit y f)) :
    Function.Injective (X.orbitRoot y f s) := by
  intro x z he
  apply (Untwist.of K C).symm.injective
  apply h
  change X.pullOrbit y f (Untwist.val x) = X.pullOrbit y f (Untwist.val z)
  rw [← X.orbitRoot_sq y f s, ← X.orbitRoot_sq y f s, he]

theorem orbitRoot_act (Y : G.AlgebraAction C) (hf : Representation.FactorsFrobenius Y.rep)
    (e : Y.Equivariant X (X.firstInvariants.val.comp f)) (g : G.Point K) (x : Untwist K C) :
    X.orbitRoot y f s ((Y.untwist s hf).act g x) =
      G.regularL g (X.orbitRoot y f s x) := by
  let := s.reduced
  let := G.coordinate_char
  apply frobenius_inj A 2
  change _ ^ 2 = Arc.leftPull g _ ^ 2
  rw [← map_pow (Arc.leftPull g), orbitRoot_sq, orbitRoot_sq, untwist_act, Untwist.val_of, pullOrbit_apply,
    pullOrbit_apply]
  have he : (f (Y.act g (Untwist.val x))).val = X.act g (f (Untwist.val x)).val :=
    (Equivariant.on_act e g _).symm
  rw [he, orbitAt_act]
  rfl

end AffineGroup.AlgebraAction
end
end CharTwo
