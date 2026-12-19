import CharTwo.VertexSchemeCharacter
import CharTwo.VertexSchemeAlgebra
import CharTwo.SymbolIndexFlags

/-!
# The scheme-theoretic U-invariants in Theorem B

The positive contraction subgroup is smooth and connected. Its
rational points are exactly the unipotent elements of the positive
Borel. The calculation of fixed functions and all weight labels is
valid on the whole scheme, including arbitrary extensions of scalars.
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

abbrev upperGroup : Subgroup (G.Point K) := F.T.rising d.twiceRho
abbrev upperScheme := Hull.scheme d.upperGroup
abbrev upperInclusion := Hull.incl d.upperGroup

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (X : G.AlgebraAction B)

theorem upperSmooth : d.upperScheme.Smooth :=
  Hull.smooth d.upperGroup (F.T.rising_connected d.twiceRho)

include red in
theorem upperPoints :
    ((d.upperInclusion.point (R := K)).range : Set (G.Point K)) = F.U := by
  rw [(d.radicals red).1]
  exact congrArg (fun H : Subgroup (G.Point K) => (H : Set (G.Point K))) (Hull.rational d.upperGroup (F.T.rising_closed d.twiceRho))

abbrev upperInvariants := AlgebraAction.subgroupFixed d.upperGroup X

include red in
theorem upperFixed_eq : X.upperFixed F = d.upperInvariants X := by
  apply Subalgebra.ext
  intro x
  rw [AlgebraAction.mem_upperFixed,(d.radicals red).1,
    upperInvariants,AlgebraAction.subgroupFixed_points _ X (F.T.rising_closed _)]
  rfl

include red in
theorem upper_test (x : B) :
    x ∈ X.upperFixed F ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S) (u : d.upperScheme.Point S),
        X.point p (d.upperInclusion.point u) x = p x := by
  rw [d.upperFixed_eq red X]
  rfl

include red in
theorem upper_coaction (x : B) :
    x ∈ X.upperFixed F ↔
      TensorProduct.map LinearMap.id (Hull.π d.upperGroup).toLinearMap (X.ρ x) =
        x ⊗ₜ[K] (1 : Hull.Coord d.upperGroup) := by
  rw [d.upperFixed_eq red X]
  exact AlgebraAction.subgroupFixed_iff _ X _

include red in
theorem upper_base (x : S ⊗[K] B) :
    x ∈ ((X.upperFixed F).toSubmodule.subtype.baseChange S).range ↔
      ∀ (R : Type) [CommRing R] [Algebra K R] (e : S →ₐ[K] R) (p : B →ₐ[K] R)
          (u : d.upperScheme.Point R),
        productMap e (X.point p (d.upperInclusion.point u)) x = productMap e p x := by
  have h (b : B) : b ∈ (X.upperFixed F).toSubmodule.subtype.range ↔
      ∀ (g : G.Point K) (hg : g ∈ d.upperGroup), X.rep.onPoints g b =
        (Hull.member d.upperGroup hg).eval 1 • b := by
    rw [Submodule.range_subtype]
    change b ∈ X.upperFixed F ↔ _
    rw [AlgebraAction.mem_upperFixed,(d.radicals red).1]
    simp only [X.act_rep,map_one,one_smul]
    rfl
  rw [Representation.eigenOver_iff X.rep d.upperGroup 1 (F.T.rising_closed _)
    (X.upperFixed F).toSubmodule.subtype_injective h x,X.eigenOver_test]
  simp only [map_one,one_mul]

/-- The torus weight criterion uses the group-like character on the
coordinate ring, evaluated on all points of the torus scheme. -/
structure SchemeUpperIso where
  equiv : d.upperInvariants X ≃ₐ[K] AddMonoidAlgebra K d.Λ
  weight : ∀ (a : F.P) (x : d.upperInvariants X),
    (∀ (S : Type) [CommRing S] [Algebra K S] (t : (Hull.scheme F.T.τ.range).Point S),
      X.rep.onTest S ((Hull.incl F.T.τ.range).point t) (1 ⊗ₜ[K] x.val) =
        ((F.T.characterCoord_groupLike a).character S t : S) ⊗ₜ[K] x.val) ↔
      ∀ i : d.Λ, i.val ≠ a → (equiv x).coeff i = 0

variable {d X}

def UpperIso.scheme (e : d.UpperIso X) : d.SchemeUpperIso X where
  equiv := (Subalgebra.equivOfEq _ _ (d.upperFixed_eq red X).symm).trans e.equiv
  weight a x := (d.weight_test X.rep a x.val).symm.trans
    (e.weight a (Subalgebra.equivOfEq _ _ (d.upperFixed_eq red X).symm x))

def SchemeUpperIso.upper (e : d.SchemeUpperIso X) : d.UpperIso X where
  equiv := (Subalgebra.equivOfEq _ _ (d.upperFixed_eq red X)).trans e.equiv
  weight a x := (d.weight_test X.rep a x.val).trans
    (e.weight a (Subalgebra.equivOfEq _ _ (d.upperFixed_eq red X) x))

include red in
theorem schemeUpper_iff :
    Nonempty (d.SchemeUpperIso X) ↔ Nonempty (d.UpperIso X) :=
  ⟨fun ⟨e⟩ => ⟨e.upper red⟩,fun ⟨e⟩ => ⟨e.scheme red⟩⟩

end
end CharTwo.AffineGroup.Flag.Data
