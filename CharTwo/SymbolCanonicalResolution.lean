import CharTwo.SymbolCanonicalInternal
import CharTwo.VertexRationalMaps

/-!
# Rational actions on canonical modules in equivalent presentations

An invariant generator realizes every piece as a rational submodule of
the algebra. The comparison with any graded injective resolution preserves
these actions and all multiplication maps. A graded equivariant algebra
equivalence then gives a morphism of rational canonical modules.
-/
namespace CharTwo.Canonical
noncomputable section
open AffineGroup
set_option autoImplicit false
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ}
  {G : AffineGroup K A} {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {D : ℕ} {p : ℤ}

namespace Graded.FixedGenerator
variable {hx : Graded U X} (h : hx.FixedGenerator D p)
  (hf : ∀ i, Module.Finite K (U.space i))
  (hs : ∀ i (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i)
include h hf hs

theorem rational :
    ∃ (w : Omega U D p) (hw : Generates w),
      (∀ g, hx.omegaAction D p g w = w) ∧
      ∀ i : ℤ, Module.Finite K (Omega U D (i+p)) ∧
        ∃ Z : G.Representation (Omega U D (i+p)),
        (∀ g x, Representation.onPoints Z g x = hx.omegaAction D (i+p) g x) ∧
        Z.Intertwines X.rep ((U.space i).subtype.comp (hw.equiv i).symm.toLinearMap) := by
  obtain ⟨w,hw,hg⟩ := h
  refine ⟨w,hw,hg,fun i => ?_⟩
  let := hf i
  refine ⟨Module.Finite.equiv (hw.equiv i),hx.realize _ (hw.equiv i) (fun g a => ?_) (hs i)⟩
  change hx.omegaAction D (i+p) g (omegaMul a w) = omegaMul _ w
  rw [Graded.omegaAction_scale,hg]

theorem unique_rational (hd : G.separating) (j : ℤ) :
    Module.Finite K (Omega U D j) ∧
      ∃! Z : G.Representation (Omega U D j),
        ∀ g x, Representation.onPoints Z g x = hx.omegaAction D j g x := by
  let P (k : ℤ) : Prop := Module.Finite K (Omega U D k) ∧
    ∃! Z : G.Representation (Omega U D k),
      ∀ g x, Representation.onPoints Z g x = hx.omegaAction D k g x
  suffices aux : ∀ i : ℤ, P (i+p) from
    Eq.mp (congrArg P (sub_add_cancel j p)) (aux (j-p))
  intro i
  obtain ⟨w,hw,_,he⟩ := h.rational hf hs
  obtain ⟨hfin,Z,hZ,_⟩ := he i
  exact ⟨hfin,Z,hZ,fun B hB => Representation.equals_on_points hd
    fun g x => (hB g x).trans (hZ g x).symm⟩

variable [CharP K 2] (L : Internal U) (B : Resolution U) (e : (B.obj 0).Iso (cochains U 0))
  (u : ∀ g : G.Point K, B.ActionLift e hx g)

theorem arbitrary :
    ∃ z : B.Omega D p, B.Generates z ∧
      (∀ g, Resolution.dualAction L u D p g z = z) ∧
      ∀ i : ℤ, Module.Finite K (B.Omega D (i+p)) ∧
        ∃ f : U.space i ≃ₗ[K] B.Omega D (i+p),
        (∀ a, f a = B.omegaMul a z) ∧ ∃ Z : G.Representation (B.Omega D (i+p)),
        (∀ g x, Representation.onPoints Z g x = Resolution.dualAction L u D (i+p) g x) ∧
        Z.Intertwines X.rep ((U.space i).subtype.comp f.symm.toLinearMap) := by
  obtain ⟨w,hw,hg⟩ := h
  refine ⟨_,(B.generates_iff L e w).mpr hw,fun g => ?_,fun i => ?_⟩
  · exact (Resolution.omegaEquiv_action L u g D p w).symm.trans (congrArg
      (B.omegaEquiv L e D p) (hg g))
  let f := (hw.equiv i).trans (B.omegaEquiv L e D (i+p))
  let := hf i
  refine ⟨Module.Finite.equiv f,f,fun a => B.omegaEquiv_mul L e a w,
    hx.realize _ f (fun g a => ?_) (hs i)⟩
  change Resolution.dualAction L u D (i+p) g
    (B.omegaEquiv L e D _ (omegaMul a w)) = B.omegaEquiv L e D _ (omegaMul _ w)
  exact (Resolution.omegaEquiv_action L u g D (i+p) (omegaMul a w)).symm.trans
    (congrArg (B.omegaEquiv L e D (i+p))
      ((hx.omegaAction_scale g a w).trans (congrArg (omegaMul (hx.scalar g i a)) (hg g))))

end Graded.FixedGenerator

theorem GradingEquiv.intertwines (d : GradingEquiv U V) (hx : Graded U X) (hy : Graded V Y)
    (h : X.Equivariant Y d.e.toAlgHom) (hd : G.separating)
    {Z : G.Representation (Omega U D p)} {B : G.Representation (Omega V D p)}
    (hz : ∀ g x, Representation.onPoints Z g x = hx.omegaAction D p g x)
    (hb : ∀ g x, Representation.onPoints B g x = hy.omegaAction D p g x) :
    Z.Intertwines B (d.omegaEquiv D p).toLinearMap := by
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  rw [hz,hb]
  exact (d.omegaEquiv_action hx hy (fun g a => h.on_act g a) g D p x).symm

end
end CharTwo.Canonical
