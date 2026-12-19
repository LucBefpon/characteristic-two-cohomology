import CharTwo.DerivedNaturality

/-! # Equivariant algebra equivalences and inverse scalar twist -/
namespace CharTwo
noncomputable section
set_option autoImplicit false

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {X : G.AlgebraAction R}
    {Y : G.AlgebraAction S} {e : R ≃ₐ[K] S}

namespace Untwist
variable [CharP K 2]

def equiv (e : R ≃ₐ[K] S) : Untwist K R ≃ₐ[K] Untwist K S where
  __ := (of K R).symm.trans (e.toRingEquiv.trans (of K S))
  commutes' c := congrArg (of K S) (e.commutes (c^2))

theorem equiv_val (x : Untwist K R) :
    (equiv e x).val = e x.val := rfl

theorem equiv_sub {P : Submodule K R} {Q : Submodule K S}
    (h : ∀ x, e x ∈ Q ↔ x ∈ P) (x : Untwist K R) :
    equiv e x ∈ sub Q ↔ x ∈ sub P := h _

end Untwist

namespace AffineGroup

theorem rationalIso_of_points (hd : G.separating)
    (hp : ∀ (g : G.Point K) (x : R), Y.act g (e x) = e (X.act g x)) :
    RationalIso X Y e := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_iff.mpr
  intro b
  apply hd.specialize_ext
  intro g
  refine (hp g b).trans ?_
  change e (specialize R g (X.ρ b)) =
    specialize S g (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id K A) (X.ρ b))
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => rw [map_add,map_add,ht,hr,map_add,map_add]
  | tmul x a => rw [specialize_simple,map_smul,Algebra.TensorProduct.map_tmul,specialize_simple]; rfl

namespace RationalIso
variable (h : RationalIso X Y e)

include h in
theorem symm : RationalIso Y X e.symm := ⟨h.backward,h.forward⟩

include h in
theorem act (g : G.Point K) (x : R) : Y.act g (e x) = e (X.act g x) :=
  AlgebraAction.Equivariant.on_act h.forward g x

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

include h in
theorem untwist (s : G.Smooth) (hx : Representation.FactorsFrobenius X.rep)
    (hy : Representation.FactorsFrobenius Y.rep) :
    RationalIso (X.untwist s hx) (Y.untwist s hy) (Untwist.equiv e) := by
  apply rationalIso_of_points (G.separating_of_smooth s)
  intro g x
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act,Untwist.equiv_val,h.act]
  rfl

end RationalIso

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (G)
def extUntwist (s : G.Smooth) : G.AlgebraAction (Untwist K G.FirstExt) :=
  G.extAction.untwist s ((G.extAction.frobenius_factor_iff s).mpr (G.extAction_frobenius s))

theorem untwistBar (s : G.Smooth) :
    RationalIso (G.extUntwist s) (G.cupUntwist s) (Untwist.equiv G.barExt.symm) :=
  (rationalIso_of_equivariant (e := G.barExt.symm) G.ext_to_bar).untwist s _ _

end AffineGroup
end
end CharTwo
