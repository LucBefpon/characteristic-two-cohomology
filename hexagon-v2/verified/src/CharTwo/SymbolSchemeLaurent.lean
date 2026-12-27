import CharTwo.VertexSchemeTorusPoints
import CharTwo.VertexSubgroupEquations

/-!
# Arbitrary natural maps from a split torus

A family of homomorphisms on all test algebras gives a pullback on
the Laurent algebra by evaluation at its universal tuple of units.
This works over finite fields too.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A S R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {G : AffineGroup K A} {r : ℕ}

structure SplitMap (G : AffineGroup K A) (r : ℕ) where
  hom : ∀ (S : Type) [CommRing S] [Algebra K S], (Fin r → Sˣ) →* G.Point S
  natural : ∀ {S R : Type} [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
    (p : S →ₐ[K] R) (x : Fin r → Sˣ),
    Point.extend p (hom S x) = hom R (fun i => Units.map p.toRingHom.toMonoidHom (x i))

namespace SplitMap
abbrev Laurent (K : Type) [Field K] (r : ℕ) := AddMonoidAlgebra K (Lattice r)

def universal (K : Type) [Field K] (r : ℕ) (i : Fin r) : (Laurent K r)ˣ :=
  (AddMonoidAlgebra.of K (Lattice r)).toHomUnits (Multiplicative.ofAdd (Torus.chartIndex i))

def eval (K : Type) [Field K] [Algebra K S] (t : Fin r → Sˣ) : Laurent K r →ₐ[K] S :=
  AddMonoidAlgebra.lift K _ _ (Torus.testMonomial t)

def tuple (p : Laurent K r →ₐ[K] S) (i : Fin r) : Sˣ :=
  Units.map p.toRingHom.toMonoidHom (universal K r i)

theorem eval_single (t : Fin r → Sˣ) (a : Lattice r) (c : K) :
    eval K t (AddMonoidAlgebra.single a c) = c • ((∏ i, t i ^ a i : Sˣ) : S) :=
  AddMonoidAlgebra.lift_single _ _ _

theorem tuple_eval (t : Fin r → Sˣ) : tuple (eval K t) = t := by
  funext i
  apply Units.ext
  change eval K t (AddMonoidAlgebra.single (Torus.chartIndex i) 1) = _
  rw [eval_single,Torus.chartIndex_eval,one_smul]

theorem eval_tuple (p : Laurent K r →ₐ[K] S) : eval K (tuple p) = p := by
  apply AlgHom.ext
  intro z
  induction z using AddMonoidAlgebra.induction_on with
  | of a =>
    let m := (p.toRingHom.toMonoidHom.comp (AddMonoidAlgebra.of K (Lattice r))).toHomUnits
    have h : m (Multiplicative.ofAdd a) = ∏ i, tuple p i ^ a i := by
      conv_lhs => rw [←Torus.chartIndex_sum a,ofAdd_sum,map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ofAdd_zsmul,map_zpow]
      exact congrArg (· ^ a i) (Units.ext rfl)
    rw [AddMonoidAlgebra.of_apply,eval_single,one_smul]
    exact congrArg Units.val h.symm
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul c x hx => rw [map_smul,map_smul,hx]

variable (f : G.SplitMap r)

def pull : A →ₐ[K] Laurent K r := (f.hom _ (universal K r)).eval

theorem hom_eval (t : Fin r → Sˣ) (a : A) :
    (f.hom S t).eval a = eval K t (f.pull a) := by
  have he : Point.extend (eval K t) (f.hom _ (universal K r)) =
      f.hom S (tuple (eval K t)) := f.natural _ _
  rw [tuple_eval] at he
  exact congrArg (fun g : G.Point S => g.eval a) he.symm

theorem regular (a : A) : ∃ (T : Finset (Lattice r)) (c : Lattice r → K),
    ∀ t, (f.hom K t).eval a = ∑ i ∈ T, c i * (Lattice.character i t : K) := by
  refine ⟨(f.pull a).coeff.support,(f.pull a).coeff,fun t => ?_⟩
  rw [f.hom_eval,eval,AddMonoidAlgebra.lift_apply,Finsupp.sum]
  rfl

def ClosedImmersion : Prop :=
  (∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (f.hom S)) ∧
  ∃ I : Ideal A, ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
    x ∈ (f.hom S).range ↔ I ≤ RingHom.ker x.eval.toRingHom

end SplitMap
end
end CharTwo.AffineGroup
