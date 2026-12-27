import CharTwo.VertexBorelRadical
import CharTwo.VertexSchemeFlags

/-!
# Theorem B for any presentation of the Borel and its radical

The contracted groups are the unipotent radicals of the two Borels
as smooth closed subgroup schemes. Choosing arbitrary presentations
of the positive Borel and its radical leaves the invariant algebra
and its formation under base change unchanged. The identification
with the weight-graded monoid algebra uses these very invariants.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B C E S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing E] [Algebra K E] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {D : AffineGroup K C} {J : AffineGroup K E}

def Hom.invariants (v : J.Hom G) (X : G.AlgebraAction B) : Subalgebra K B where
  carrier := {x | ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S)
    (z : J.Point S), X.point p (v.point z) x = p x}
  algebraMap_mem' c _ _ _ p g := ((X.point p _).commutes c).trans (p.commutes c).symm
  zero_mem' _ _ _ p _ := (map_zero _).trans (map_zero p).symm
  one_mem' _ _ _ p _ := (map_one _).trans (map_one p).symm
  add_mem' {x y} hx hy S _ _ p g := by rw [map_add,hx S p g,hy S p g,map_add]
  mul_mem' {x y} hx hy S _ _ p g := by rw [map_mul,hx S p g,hy S p g,map_mul]

namespace Flag.Data
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {F : G.Flag} (d : F.Data) (red : G.Reductive)

theorem upper_radical : (Torus.risingInto (d.halves red).1).UnipotentRadical :=
  Torus.risingRadical _

theorem lower_radical : (Torus.risingInto (d.halves red).2).UnipotentRadical :=
  Torus.risingRadical _

variable [IsReduced C] {f : D.Hom G} (hf : f.ClosedImmersion)
    (he : (f.point (R := K)).range = F.plus) {u : J.Hom D}
    (hu : u.UnipotentRadical) (X : G.AlgebraAction B)

include d red hf he

theorem radical_exists :
    ∃ w : d.upperScheme.Hom D, w.UnipotentRadical ∧ f.comp w = d.upperInclusion := by
  let := hf.finite_type
  exact Torus.radicalOfClosed hf D.separating_of_reduced (he.trans (d.halves red).1)

include hu

theorem radical_range :
    ((f.comp u).point (R := S)).range = (d.upperInclusion.point (R := S)).range := by
  let := hf.finite_type
  exact Torus.radicalOfClosed_range hf D.separating_of_reduced (he.trans (d.halves red).1) hu

theorem upper_any_radical (x : B) :
    x ∈ X.upperFixed F ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S) (z : J.Point S),
        X.point p (f.point (u.point z)) x = p x := by
  rw [d.upper_test red]
  constructor
  · intro h S _ _ p z
    obtain ⟨y,hy⟩ := (d.radical_range red hf he hu (S := S)).le
      (show (f.comp u).point z ∈ ((f.comp u).point (R := S)).range from ⟨z,rfl⟩)
    exact (congrArg (fun g => X.point p g x) hy.symm).trans (h S p y)
  intro h S _ _ p y
  obtain ⟨z,hz⟩ := (d.radical_range red hf he hu (S := S)).ge
    (show d.upperInclusion.point y ∈ (d.upperInclusion.point (R := S)).range from ⟨y,rfl⟩)
  exact (congrArg (fun g => X.point p g x) hz.symm).trans (h S p z)

theorem upper_base_any_radical (x : S ⊗[K] B) :
    x ∈ ((X.upperFixed F).toSubmodule.subtype.baseChange S).range ↔
      ∀ (R : Type) [CommRing R] [Algebra K R] (e : S →ₐ[K] R) (p : B →ₐ[K] R)
        (z : J.Point R), productMap e (X.point p (f.point (u.point z))) x = productMap e p x := by
  rw [d.upper_base red]
  constructor
  · intro h R _ _ e p z
    obtain ⟨y,hy⟩ := (d.radical_range red hf he hu (S := R)).le
      (show (f.comp u).point z ∈ ((f.comp u).point (R := R)).range from ⟨z,rfl⟩)
    exact (congrArg (fun g => productMap e (X.point p g) x) hy.symm).trans (h R e p y)
  intro h R _ _ e p y
  obtain ⟨z,hz⟩ := (d.radical_range red hf he hu (S := R)).ge
    (show d.upperInclusion.point y ∈ (d.upperInclusion.point (R := R)).range from ⟨y,rfl⟩)
  exact (congrArg (fun g => productMap e (X.point p g) x) hz.symm).trans (h R e p z)

theorem upper_algebra : (f.comp u).invariants X = d.upperInvariants X := by
  rw [←d.upperFixed_eq red X]
  exact Subalgebra.ext fun x => (d.upper_any_radical red hf he hu X x).symm

theorem upper_iso_any_radical (h : d.SchemeWeights red X) :
    ∃ e : (f.comp u).invariants X ≃ₐ[K] AddMonoidAlgebra K d.Λ,
      ∀ (a : F.P) (x : (f.comp u).invariants X),
        (∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
          X.rep.onTest S ((Hull.incl F.T.τ.range).point ((F.T.chartEquiv S).symm t))
            (1 ⊗ₜ[K] x.val) = ((∏ i, t i ^ a i : Sˣ) : S) ⊗ₜ[K] x.val) ↔
          ∀ i : d.Λ, i.val ≠ a → (e x).coeff i = 0 := by
  obtain ⟨e⟩ := h.upper
  let i := Subalgebra.equivOfEq _ _ (d.upper_algebra red hf he hu X)
  refine ⟨i.trans e.equiv,fun a x => ?_⟩
  rw [←d.weight_laurent]
  exact (d.weight_test X.rep a x.val).trans (e.weight a (i x))

end Flag.Data
end
end CharTwo.AffineGroup
